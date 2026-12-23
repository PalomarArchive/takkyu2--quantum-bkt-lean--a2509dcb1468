module

public import QXY.AverageRemoval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A whole interval of deletion inequalities is certified by its two endpoints. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Real QXY.Ray QXY.Mark

variable {a b x h t K u : ℝ}

def headroom (K x : ℝ) := 1-K/x
def strip (a h x : ℝ) := sqrt (1-(a+h*x)^2)
def coversStep (a h u K x : ℝ) := (u*x)^2 ≤ (x-K)^2*(1-(a+h*x)^2)

theorem headroom_nonneg (hx : 0 < x) (hk : K ≤ x) : 0 ≤ headroom K x :=
  sub_nonneg.mpr ((div_le_one hx).mpr hk)

theorem headroom_chord {L H : ℝ} (hk : 0 ≤ K) (hl : 0 < L) (hh : 0 < H)
    (hx : 0 < x) (ht : 0 ≤ t) (hu : t ≤ 1) (he : x = (1-t)*L+t*H) :
    (1-t)*headroom K L+t*headroom K H ≤ headroom K x := by
  unfold headroom
  field_simp
  rw [he]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hk ht) (sub_nonneg.mpr hu))
    (sq_nonneg (H-L))]

theorem strip_chord {L H : ℝ} (hl : |a+h*L| < 1) (hu : |a+h*H| < 1)
    (ht : 0 ≤ t) (hb : t ≤ 1) (he : x = (1-t)*L+t*H) :
    (1-t)*strip a h L+t*strip a h H ≤ strip a h x := by
  have h₁ : strip a h L ^ 2 = 1-(a+h*L)^2 := Real.sq_sqrt (pos_core hl).le
  have h₂ : strip a h H ^ 2 = 1-(a+h*H)^2 := Real.sq_sqrt (pos_core hu).le
  rw [he]
  apply Real.le_sqrt_of_sq_le
  have hh := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hb))
    (add_nonneg (sq_nonneg (strip a h L-strip a h H)) (sq_nonneg (h*(H-L))))
  linarith only [hh,congrArg ((1-t)*·) h₁,congrArg (t*·) h₂]

theorem step_iff (hx : 0 < x) (hr : |a+h*x| < 1) (hk : K ≤ x) (hu : 0 ≤ u) :
    coversStep a h u K x ↔ u ≤ headroom K x*strip a h x := by
  have hn : 0 ≤ headroom K x*strip a h x :=
    mul_nonneg (headroom_nonneg hx hk) (Real.sqrt_nonneg _)
  rw [← sq_le_sq₀ hu hn,mul_pow,strip,Real.sq_sqrt (pos_core hr).le,
    ← mul_le_mul_iff_right₀ (pow_pos hx 2),← mul_pow,← mul_assoc,← mul_pow,
    show x*headroom K x=x-K by unfold headroom; field_simp,mul_comm x u]
  rfl

theorem step_between {L H : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hr : a+h*H < 1) (hu : 0 ≤ u)
    (hk : 0 ≤ K) (hl : 0 < L) (hK : K ≤ L) (hlt : L < H)
    (h₁ : coversStep a h u K L) (h₂ : coversStep a h u K H)
    (hlo : L ≤ x) (hhi : x ≤ H) : coversStep a h u K x := by
  have hr' (z : ℝ) (hz : L ≤ z) (hs : z ≤ H) : |a+h*z| < 1 := by
    rw [abs_of_nonneg (add_nonneg ha (mul_nonneg hh (hl.le.trans hz)))]
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left hs hh) _) hr
  have hx := hl.trans_le hlo
  have hH := hl.trans hlt
  let t := (x-L)/(H-L)
  have hp := sub_pos.mpr hlt
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hp.le
  have hb : t ≤ 1 := (div_le_one hp).mpr (by linarith)
  have he : x = (1-t)*L+t*H := by unfold t; field_simp; ring
  have h₃ := hr' L le_rfl hlt.le
  have h₄ := hr' H hlt.le le_rfl
  rw [step_iff hl h₃ hK hu] at h₁
  rw [step_iff hH h₄ (hK.trans hlt.le) hu] at h₂
  rw [step_iff hx (hr' _ hlo hhi) (hK.trans hlo) hu]
  have h₅ : headroom K L ≤ headroom K H :=
    sub_le_sub_left (div_le_div_of_nonneg_left hk hl hlt.le) _
  have h₆ : strip a h H ≤ strip a h L :=
    Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀
      (add_nonneg ha (mul_nonneg hh hl.le))
      (add_le_add_right (mul_le_mul_of_nonneg_left hlt.le hh) _) _) _)
  refine le_trans ?_ (mul_le_mul (headroom_chord hk hl hH hx ht hb he) (strip_chord h₃ h₄ ht hb he)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hb) (Real.sqrt_nonneg _))
      (mul_nonneg ht (Real.sqrt_nonneg _))) (headroom_nonneg hx (hK.trans hlo)))
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hb))
    (mul_nonneg (sub_nonneg.mpr h₅) (sub_nonneg.mpr h₆)),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb),mul_le_mul_of_nonneg_left h₂ ht]

end QXY.Polar
