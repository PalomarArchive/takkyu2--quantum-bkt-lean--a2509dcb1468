module

public import QXY.CycleTrace

/-! Exact exchange of time and space in a finite tensor network. Each crossing state
is recorded once. The local kernel does not depend on the number of columns. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {D K I : Type} [Fintype D] [DecidableEq D] [CommSemiring K] [Fintype I]
  {n k : ℕ}

def layer (C : Coord n → I → I → Mat D K) : Mat (Coord n → D) K :=
  ∑ a : Coord n → I, tensor (fun x => C x (a (x-1)) (a x))

def cutTransfer (k : ℕ) (W : I → I → Mat D K) (B : Mat D K) : Mat (Fin k → I) K :=
  Matrix.of fun s t => ((List.ofFn (fun j => W (s j) (t j))).prod * B).trace

theorem product_tensor {X : Type} [Fintype X] [DecidableEq X]
    (a : Fin k → X → Mat D K) :
    (List.ofFn (fun j => tensor (a j))).prod =
      tensor (fun x => (List.ofFn (fun j => a j x)).prod) := by
  induction k with
  | zero => simp [tensor_one]
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,ih,tensor_mul]
    congr 1
    funext x
    rw [List.ofFn_succ (f := fun j => a j x),List.prod_cons]

def rearrange (X Y I : Type) : (X → Y → I) ≃ (Y → X → I) where
  toFun a x y := a y x
  invFun a x y := a y x
  left_inv _ := rfl
  right_inv _ := rfl

theorem time_space (C : Coord n → I → I → Mat D K) (B : Coord n → Mat D K) (k : ℕ) :
    (layer C ^ k * tensor B).trace =
      (cycleProd (fun x => cutTransfer k (C x) (B x))).trace := by
  rw [layer,ordered_pow,Finset.sum_mul,trace_sum,cycle_trace]
  refine Fintype.sum_equiv (rearrange (Fin k) (Coord n) I) _ _ (fun a => ?_)
  rw [List.map_ofFn,Function.comp_def,
    product_tensor (fun j x => C x (a j (x-1)) (a j x)),tensor_mul,tensor_trace]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem tensor_weight {X : Type} [Fintype X] (A : X → Mat D K) (u : X → K) :
    tensor (fun x => u x • A x) = (∏ x, u x) • tensor A := by
  ext i j
  simp [tensor,prod_mul_distrib]

omit [Fintype I] in
theorem list_weight {L : Type} (A : L → Mat D K) (u : L → K) (w : List L) :
    (w.map fun x => u x • A x).prod = (w.map u).prod • (w.map A).prod := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.map_cons,List.prod_cons,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rfl

omit [Fintype I] in
theorem transfer_weight (W : I → I → Mat D K) (B : Mat D K) (p q : I → K)
    (s t : Fin k → I) :
    cutTransfer k (fun a b => (p a * q b) • W a b) B s t =
      ((∏ i, p (s i)) * (∏ i, q (t i))) * cutTransfer k W B s t := by
  have h := list_weight (fun j => W (s j) (t j)) (fun j => p (s j) * q (t j))
    (List.ofFn (id : Fin k → Fin k))
  simp only [List.map_ofFn,Function.comp_id,List.prod_ofFn,prod_mul_distrib] at h
  rw [cutTransfer,cutTransfer,Matrix.of_apply,Matrix.of_apply,h,Matrix.smul_mul,trace_smul,smul_eq_mul]

omit [DecidableEq D] [Fintype D] in
theorem layer_weight (W : I → I → Mat D K) (p : I → K) (q : Coord n → I → K) :
    layer (fun x a b => (p a * q x b) • W a b) =
      ∑ a : Coord n → I, (∏ x, p (a x) * q x (a x)) •
        tensor (fun x => W (a (x-1)) (a x)) := by
  refine sum_congr rfl fun a _ => ?_
  rw [tensor_weight (fun x => W (a (x-1)) (a x)) (fun x => p (a (x-1)) * q x (a x)),
    prod_mul_distrib,prod_mul_distrib]
  have he : ∏ x, p (a (x-1)) = ∏ x, p (a x) :=
    Equiv.prod_comp (Equiv.subRight (1 : Coord n)) (fun x => p (a x))
  rw [he]

end QXY
