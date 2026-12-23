module

public import QXY.Rectangle

/-! Contraction of a cyclic chain of matrices indexed by a periodic coordinate. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {D K : Type} [Fintype D] [DecidableEq D] [CommSemiring K] {n k : ℕ}

theorem open_trace (f : Fin k → Mat D K) (x y : D) (B : Mat D K) :
    ((List.ofFn f).prod * B) x y =
      ∑ s : Fin k → D, (∏ i, f i (extendSlot x s i.castSucc) (s i)) *
        B (extendSlot x s (Fin.last k)) y := by
  induction k generalizing x with
  | zero =>
    simp [extendSlot,show (Fin.last 0) = 0 from rfl]
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,mul_assoc,Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (n := k) fun _ => D),Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [ih,Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply,extendSlot,Fin.castSucc_succ,Fin.cons_succ,
      show (0:Fin (k+1)).castSucc = 0 from rfl,Fin.cons_zero,
      show Fin.last (k+1) = (Fin.last k).succ from rfl,mul_assoc]

theorem cyclic_trace_fin (f : Fin (k+1) → Mat D K) :
    (List.ofFn f).prod.trace = ∑ s : Fin (k+1) → D,
      ∏ i, f i (extendSlot (s (Fin.last k)) s i.castSucc) (s i) := by
  rw [← mul_one (List.ofFn f).prod,trace]
  simp only [diag_apply,open_trace]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hend (x : D) : extendSlot x s (Fin.last (k+1)) = s (Fin.last k) :=
    Fin.cons_succ (α := fun _ => D) x s (Fin.last k)
  rw [sum_eq_single_of_mem (s (Fin.last k)) (mem_univ _)]
  · erw [hend,Matrix.one_apply_eq,mul_one]
  intro z _ hz
  erw [hend,Matrix.one_apply_ne hz.symm,mul_zero]

def zIndex (n : ℕ) : Fin (side n) ≃ Coord n where
  toFun i := i.val
  invFun x := ⟨x.val,x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

@[simp] theorem zIndex_val (i : Fin (side n)) : (zIndex n i).val = i.val :=
  ZMod.val_natCast_of_lt i.isLt

omit [Fintype D] [DecidableEq D] in
theorem extend_prev (s : Coord n → D) (i : Fin (side n)) :
    extendSlot (s (zIndex n (Fin.last (n+3)))) (s ∘ zIndex n) i.castSucc =
      s (zIndex n i - 1) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change s (zIndex n (Fin.last (n+3))) = s ((↑(0:ℕ) : Coord n) - 1)
    rw [Nat.cast_zero,zero_sub]
    congr 1
  rw [Fin.castSucc_succ,extendSlot, Fin.cons_succ,Function.comp_apply]
  change s (j.val : Coord n) = s ((↑(j.val+1):Coord n)-1)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

def cycleProd (f : Coord n → Mat D K) := (List.ofFn (f ∘ zIndex n)).prod

theorem cycle_trace (f : Coord n → Mat D K) :
    (cycleProd f).trace = ∑ s : Coord n → D, ∏ x, f x (s (x-1)) (s x) := by
  rw [cycleProd,cyclic_trace_fin]
  symm
  refine Fintype.sum_equiv ((zIndex n).symm.arrowCongr (Equiv.refl D)) _ _ fun s => ?_
  symm
  refine Fintype.prod_equiv (zIndex n) _ _ fun i => ?_
  change f (zIndex n i) (extendSlot (s (zIndex n (Fin.last (n+3)))) (s ∘ zIndex n)
    i.castSucc) (s (zIndex n i)) = _
  rw [extend_prev]

theorem cycle_const (A : Mat D K) : cycleProd (n := n) (fun _ => A) = A ^ side n := by
  rw [cycleProd, Function.comp_def, List.ofFn_const, List.prod_replicate]

end QXY
