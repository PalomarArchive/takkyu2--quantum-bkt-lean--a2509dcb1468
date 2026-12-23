module

public import QXY.PolarRange
public import QXY.StripWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Protection of the two endpoint spin states controls the incident trajectory from both ends. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough QXY.Mark

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {r : ℝ}
  {I : Type} [Fintype I] {s : Schedule d I}

def LargeCap (m : ℕ) := 700 ≤ cap m

theorem Protected.calibrated (h : Protected σ τ x) (hm : LargeCap m) :
    Calibrated (Mark.phase σ τ x) := by
  refine ⟨mid_bound h (by norm_num),?_⟩
  have hh := cap_pos m
  change 1/(2*cap m) ≤ _
  unfold LargeCap at hm
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem Protected.pair (h : Protected σ τ x) :
    |mz (σ x)| ≤ (27/100)*cap m ∧ |mz (τ x)| ≤ (27/100)*cap m := by
  have hp := cap_pos m
  unfold Protected averageSq at h
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [sq_abs] <;>
    linarith only [h,sq_nonneg (cap m),sq_nonneg (mz (σ x)),sq_nonneg (mz (τ x))]

theorem Protected.linear (h : Protected σ τ x) (ht : 0 ≤ r) (hu : r ≤ 1) :
    |((σ x).val:ℝ) + ((τ x).val - ((σ x).val:ℝ))*r - spin m| ≤ (27/100)*cap m := by
  obtain ⟨h₀,h₁⟩ := h.pair
  rw [abs_le] at h₀ h₁ ⊢
  unfold mz at h₀ h₁
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₀.1 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_right h₁.1 ht]
  linarith only [mul_le_mul_of_nonneg_right h₀.2 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right h₁.2 ht]

theorem sign_change (p : I → Arc n) (x : Site n) (hs : Separate s) :
    totalSign (fun u => jump x u.2) (inc x (cloud p s)) = changeAt p x s := by
  rw [totalSign,inc,sum_subset (filter_subset ..) (fun w hw hn =>
    jump_zero (show ¬hit x w.2 from fun hh => hn (mem_filter.mpr ⟨hw,hh⟩))),
    cloud,sum_image (hs.inj p)]
  exact change_sum p x s

theorem Protected.ends (h : Protected σ τ x) (p : I → Arc n) (hs : Separate s)
    (hx : (σ x).val + changeAt p x s = (τ x).val) :
    Ends (Mark.phase σ τ x) (inc x (cloud p s)) (fun u => jump x u.2) := by
  have hp := cap_pos m
  constructor
  · rw [sign_change p x hs,show (Mark.phase σ τ x).c-(Mark.phase σ τ x).h*changeAt p x s =
        mz (σ x)/cap m by
      rw [show changeAt p x s = (τ x).val - ((σ x).val:ℝ) by linarith]
      unfold Mark.phase mz; dsimp only; field_simp; ring,abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr h.pair.1
  rw [sign_change p x hs,show (Mark.phase σ τ x).c+(Mark.phase σ τ x).h*changeAt p x s =
      mz (τ x)/cap m by
    rw [show changeAt p x s = (τ x).val - ((σ x).val:ℝ) by linarith]
    unfold Mark.phase mz; dsimp only; field_simp; ring,abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr h.pair.2

end QXY.Polar
