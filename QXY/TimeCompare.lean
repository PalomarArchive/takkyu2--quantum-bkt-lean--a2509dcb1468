module

public import QXY.Isolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All time separations are bounded by a volume-independent multiple of
the equal-time value at the same two spatial positions. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {m n : ℕ} {c d : ℝ}

theorem transverse_floor (m : ℕ) (i : Digit m) : 1 ≤ upDown m i + downUp m i := by
  have hn : (i.val:ℝ) ≤ m + 1 := by exact_mod_cast (show i.val ≤ m+1 by omega)
  unfold upDown downUp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) (sub_nonneg.mpr hn)]

theorem sx_floor (m : ℕ) (x : Site n) : EntryLE 1 (sx m x * sx m x) := by
  intro i j
  by_cases he : i = j
  · subst j
    rw [Matrix.one_apply_eq,sx,add_mul,mul_add,mul_add,pm_diagonal,mp_diagonal]
    simp only [Matrix.add_apply,diagonal_apply_eq]
    have h := raise_nn m x
    have h' : PositiveEntries (lower m x) := h.transpose
    linarith only [h.mul h i i,h'.mul h' i i,transverse_floor m (i x)]
  rw [Matrix.one_apply_ne he]
  exact (sx_nn m x).mul (sx_nn m x) _ _

theorem diagonal_time (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x : Site n) :
    1 ≤ Real.exp (8 * (c+d) * cap m ^ 2) * corr m c d x x := by
  let P : Finset (Site n) := {x}
  have hx : x ∈ P := mem_singleton_self _
  have hs := sx_nn m x
  have h₁ := (rest_le hc m P).mul (EntryLE.refl _) (evol_nn hc m n) hs
  have h₂ := h₁.mul (rest_le hd m P) ((evol_nn hc m n).mul hs) (outside_nn hd m P).heat
  have h₃ := (h₂.mul (EntryLE.refl _) (((evol_nn hc m n).mul hs).mul (evol_nn hd m n)) hs).trace
  rw [Matrix.mul_assoc (rest m P c) (sx m x),rest_comm m d hx,← Matrix.mul_assoc,
    rest_mul,Matrix.mul_assoc] at h₃
  have hh := (outside_nn (add_nonneg hc hd) m P).heat
  have h₄ := ((EntryLE.refl (rest m P (c+d))).mul (sx_floor m x) hh positive_one).trace
  rw [mul_one] at h₄
  have h₅ := rest_cost (add_nonneg hc hd) m P
  rw [show P.card = 1 from card_singleton _,Nat.cast_one,mul_one] at h₅
  apply le_of_mul_le_mul_right _ (part_pos m n (c+d))
  rw [one_mul,mul_assoc,corr_part]
  exact h₅.trans (mul_le_mul_of_nonneg_left (h₄.trans h₃) (Real.exp_pos _).le)

def timeCost (m : ℕ) (c : ℝ) := 4 * cap m^2 * Real.exp (8*c*cap m^2)

theorem timeCost_pos (m : ℕ) (c : ℝ) : 0 < timeCost m c := by
  unfold timeCost
  have := cap_pos m
  positivity

theorem time_le_equal (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ℕ) (x y : Site n) :
    corr m c d x y ≤ timeCost m (c+d) * equalCorr m (c+d) x y := by
  have h := mul_le_mul_of_nonneg_left (diagonal_time hc hd m y) (corr_nn hc hd m x y)
  have h' := mul_le_mul_of_nonneg_left (join_time hc hd m x y y)
    (Real.exp_pos (8 * (c+d)*cap m^2)).le
  unfold timeCost
  linarith only [h,h']

end QXY
