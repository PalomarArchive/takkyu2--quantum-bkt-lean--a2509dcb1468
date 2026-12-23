module

public import QXY.RemoveUp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sign-weighted average of the endpoint corrections is at most one. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {I : Type} {S T : Finset I} {u h x y : ℝ} {i j : I} {t w e : I → ℝ}


open Real
variable {a d : ℝ}

def rebate (a d : ℝ) := Real.exp ((logAmp (a+d)-logAmp (a-d))/2)

theorem rebate_flip (a d : ℝ) : rebate a (-d) = (rebate a d)⁻¹ := by
  rw [rebate,rebate,sub_neg_eq_add,← sub_eq_add_neg,← exp_neg]
  congr 1
  ring

theorem rebate_pos (a d : ℝ) : 0 < rebate a d := exp_pos _

theorem rebate_four (ha : 0 ≤ a) (hd : 0 ≤ d) (hx : a+d < 1) :
    rebate a d ^ 4 * (1-(a-d)^2) = 1-(a+d)^2 := by
  have hp := pos_core (x:=a-d) (by rw [abs_lt]; constructor <;> linarith)
  have hq := pos_core (x:=a+d) (by rw [abs_lt]; constructor <;> linarith)
  rw [rebate,logAmp,logAmp,← Real.exp_nat_mul,
    show (↑(4:ℕ):ℝ)*((log (1-(a+d)^2)/2-log (1-(a-d)^2)/2)/2)=
      log (1-(a+d)^2)-log (1-(a-d)^2) by push_cast; ring,exp_sub,exp_log hp,exp_log hq,
    div_mul_cancel₀ _ hp.ne']

theorem rebate_small (ha : 0 ≤ a) (hd : 0 ≤ d) (hx : a+d < 1) :
    rebate a d ≤ 1 := by
  have he := logAmp_order (x:=a+d) (y:=a-d)
    (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_le,abs_of_nonneg (add_nonneg ha hd)]; constructor <;> linarith)
  exact exp_le_one_iff.mpr (by linarith)

theorem rebate_enough (ha : 0 ≤ a) (hd : 0 ≤ d) (hle : d ≤ x) (hx : a+x < 1) :
    x-d ≤ (x+d) * rebate a d := by
  have hp := pos_core (x:=a-d) (by rw [abs_lt]; constructor <;> linarith)
  have hq := pos_core (x:=a+x) (by rw [abs_lt]; constructor <;> linarith)
  have hh : (x-d)*(1-(a-d)^2) ≤ (x+d)*(1-(a+d)^2) := by
    have hg : 0 ≤ 1-a^2-d^2-2*a*x := by nlinarith
    linarith only [mul_nonneg hd hg]
  have he := rebate_four ha hd (by linarith)
  rw [← he,← mul_assoc] at hh
  exact (le_of_mul_le_mul_right hh hp).trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (rebate_pos ..).le (rebate_small ha hd (by linarith)) (by decide))
    (by linarith))

theorem couple_pos (ha : 0 ≤ a) (hd : 0 ≤ d) (hle : d ≤ x) (hx : a+x < 1) :
    (x+d)*rebate a d + (x-d)*rebate a (-d) ≤ 2*x := by
  have ht := sub_nonneg.mpr (rebate_enough ha hd hle hx)
  have he := sub_nonneg.mpr (rebate_small ha hd (by linarith))
  rw [rebate_flip,← div_eq_mul_inv,← le_sub_iff_add_le',div_le_iff₀ (rebate_pos ..)]
  linarith only [mul_nonneg ht he]

theorem couple (ha : 0 ≤ a) (hd : |d| ≤ x) (hx : a+x < 1) :
    (x+d)*rebate a d + (x-d)*rebate a (-d) ≤ 2*x := by
  rcases le_total 0 d with h|h
  · exact couple_pos ha h ((le_abs_self _).trans hd) hx
  simpa only [← sub_eq_add_neg,sub_neg_eq_add,neg_neg,add_comm] using
    couple_pos ha (neg_nonneg.mpr h) ((neg_le_abs _).trans hd) hx

theorem total_rebate (he : Signs e S) (ha : 0 ≤ a) (hh : 0 < h) (hx : a+h*S.card < 1) :
    ∑ i ∈ S, rebate a (h*(e i*totalSign e S)) ≤ (S.card:ℝ) := by
  let d := h*totalSign e S
  have hn : |d| ≤ h*S.card := by
    rw [show d=h*totalSign e S by rfl,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left he.bound hh.le
  have hr (i) (hi : i ∈ S) : 2 * rebate a (h*(e i*totalSign e S)) =
      (1+e i)*rebate a d + (1-e i)*rebate a (-d) := by
    unfold d
    rcases he.all i hi with hi|hi <;> rw [hi] <;> ring_nf
  apply le_of_mul_le_mul_left _ (show 0 < h*2 by positivity)
  rw [mul_assoc,mul_sum,sum_congr rfl hr,sum_add_distrib,← sum_mul,← sum_mul,
    sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  have ht := couple ha hn hx
  unfold d totalSign at *
  linarith only [ht]

end QXY.Polar
