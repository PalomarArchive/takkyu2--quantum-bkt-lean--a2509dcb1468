module

public import QXY.Tensor
import Mathlib.Tactic.Positivity

/-! Local spin matrices and reduction of an arbitrary directed trace to on-site traces. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {n m : ℕ}

abbrev Digit (m : ℕ) := Fin (m+2)
abbrev LocalOp (m : ℕ) := Matrix (Digit m) (Digit m) ℝ

def plus (m : ℕ) : LocalOp m := Matrix.of fun s t =>
  if s.val = t.val + 1 then Real.sqrt ((t.val + 1 : ℝ) * (m + 1 - t.val)) else 0

theorem plus_nn (m : ℕ) : PositiveEntries (plus m) := by
  intro s t
  rw [plus, Matrix.of_apply]
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem plus_trace (m : ℕ) : 1 ≤ (plus m * (plus m)ᵀ).trace := by
  let s : Digit m := ⟨1,by omega⟩
  have h := plus_nn m
  have hx : plus m s 0 = Real.sqrt ((m : ℝ)+1) := by simp [plus, s]
  have ht := h.part h.transpose s s 0
  rw [transpose_apply, hx, ← sq, Real.sq_sqrt (by positivity)] at ht
  exact (le_add_of_nonneg_left (Nat.cast_nonneg m)).trans (ht.trans
    (single_le_sum (f := fun t => (plus m * (plus m)ᵀ) t t)
      (fun t _ => h.mul h.transpose t t) (mem_univ s)))

theorem raise_tensor (m : ℕ) (x : Site n) : raise m x = tensor (here x (plus m)) := by
  ext σ τ
  rw [tensor_here, raise, Matrix.of_apply, plus, Matrix.of_apply]
  split_ifs <;> simp_all

theorem lower_tensor (m : ℕ) (x : Site n) :
    lower m x = tensor (here x (plus m)ᵀ) := by
  rw [lower, raise_tensor, tensor_transpose]
  congr 1
  funext y
  by_cases h : y = x <;> simp [here,h]

def localHop (m : ℕ) (x : Site n) (a : Arc n) : LocalOp m :=
  here (dst a) (plus m) x * here (src a) (plus m)ᵀ x

theorem hop_tensor (m : ℕ) (a : Arc n) : hop m a = tensor (fun x => localHop m x a) := by
  rw [hop, pair, raise_tensor, lower_tensor, tensor_mul]
  rfl

theorem local_away (m : ℕ) (x : Site n) (a : Arc n) (hd : x ≠ dst a) (hs : x ≠ src a) :
    localHop m x a = 1 := by simp [localHop, here, hd, hs]

theorem local_dst (m : ℕ) (a : Arc n) : localHop m (dst a) a = plus m := by
  simp [localHop, here, (src_ne_dst a).symm]

theorem local_src (m : ℕ) (a : Arc n) : localHop m (src a) a = (plus m)ᵀ := by
  simp [localHop, here, src_ne_dst a]

def localWord (m : ℕ) (x : Site n) (u : List (Arc n)) : LocalOp m :=
  (u.map (localHop m x)).prod

theorem chain_tensor (m : ℕ) (u : List (Arc n)) :
    chain m u = tensor (fun x => localWord m x u) := by
  induction u with
  | nil => exact tensor_one.symm
  | cons a u h => rw [chain_cons, h, hop_tensor, tensor_mul]; rfl

theorem chain_trace (m : ℕ) (u : List (Arc n)) :
    (chain m u).trace = ∏ x, (localWord m x u).trace := by rw [chain_tensor, tensor_trace]

theorem tensor_complex {X D : Type} [Fintype X] (t : X → Matrix D D ℝ) :
    (tensor t).map Complex.ofReal = tensor (fun x => (t x).map Complex.ofReal) := by
  ext i j
  simp [tensor, Complex.ofReal_prod]

theorem hop_supported {P : Site n → Prop} (m : ℕ) {a : Arc n} (hs : P (src a)) (hd : P (dst a)) :
    (hop m a).map Complex.ofReal ∈ supportSpace P (Digit m) ℂ := by
  rw [hop_tensor, tensor_complex]
  apply tensor_supported
  intro x hx
  rw [local_away m x a (fun he => hx (he.symm ▸ hd)) (fun he => hx (he.symm ▸ hs))]
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

theorem real_hop_supported {P : Site n → Prop} (m : ℕ) {a : Arc n} (hs : P (src a)) (hd : P (dst a)) :
    hop m a ∈ supportSpace P (Digit m) ℝ := by
  rw [hop_tensor]
  exact tensor_supported _ (fun _ hx =>
    local_away _ _ _ (fun he => hx (he.symm ▸ hd)) (fun he => hx (he.symm ▸ hs)))

end QXY
