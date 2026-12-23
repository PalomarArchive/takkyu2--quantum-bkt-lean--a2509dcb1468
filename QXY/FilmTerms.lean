module

public import QXY.FilmPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mixture meets the angular constraints at all scales of the square trials. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Rough QXY.Cluster
variable {E : ℝ} {M : Ground n}

theorem launch_price (M : Ground n) (hM : Design n M) : Pays M 4 launch := by
  obtain ⟨b,rfl⟩ := hM
  intro f ha hb hc
  refine mural.split (by norm_num) mural_bounded (by norm_num) long_control start_recoil
    (by norm_num) (by norm_num) (by norm_num) launch_cost ha hb ?_ b
  intro e
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<296/100)]
  rcases hc e with h|h <;> linarith

theorem first_price (M : Ground n) (hM : Design n M) :
    Priced M (120/17) firstChance := by
  obtain ⟨b,rfl⟩ := hM
  intro f ha hb hc
  refine mural.split (by norm_num) mural_bounded (by norm_num) short_control
    (close_recoil (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) starter_cost ha hb ?_ b
  intro e
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<26/10)]
  linarith [hc e]

theorem tighter_ticket (k : ℕ) :
    8*Real.exp (-(694/1000)*((k:ℝ)+3)) ≤ (Rough.ticket k).prob := by
  have he : 2 ≤ Real.exp (694/1000) := by
    rw [← Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have h := pow_le_pow_left₀ (by norm_num) he (k+3)
  rw [← Real.exp_nat_mul] at h
  push_cast at h
  rw [neg_mul,Real.exp_neg]
  change 8 * _ ≤ ((2:ℝ)^k)⁻¹
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),← div_eq_inv_mul,le_div_iff₀ (by positivity),
    mul_comm 8,mul_comm (694/1000)]
  norm_num [pow_add] at h
  linarith

theorem late_cost (k : ℕ) :
    2*3*Real.exp (-2*π*((186/10)/allowance 89 k)+((186/10)/allowance 89 k)^2*(159/1000)*allowance 89 k) ≤
      (Rough.ticket k).prob := by
  have he : 0 < allowance 89 k := by unfold allowance; positivity
  refine le_trans ?_ (tighter_ticket _)
  refine mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_) (by positivity) (by norm_num)
  apply le_of_mul_le_mul_right _ he
  have hh : ((k:ℝ)+3)*allowance 89 k = 89 := mul_div_cancel₀ _ (by positivity)
  rw [show (-2*π*((186/10)/allowance 89 k)+((186/10)/allowance 89 k)^2*(159/1000)*allowance 89 k)*allowance 89 k =
    -2*π*(186/10)+(186/10)^2*(159/1000) by field_simp]
  linarith [Real.pi_gt_d2]

theorem full_terms (n : ℕ) : Terms (Design n) value 89 firstChance := by
  refine ⟨(exp_pos _).le,exp_le_one_iff.mpr (by norm_num),by norm_num,?_,first_price,?_⟩
  · rintro M ⟨b,rfl⟩
    exact mural.finish (by norm_num) mural_bounded b
  rintro k hk M ⟨b,rfl⟩ f ha hb hc
  have he : 0 < allowance 89 k := by unfold allowance; positivity
  have hu : allowance 89 k ≤ 120/17 := by
    rw [allowance,div_le_iff₀ (by positivity)]
    linarith [show (10:ℝ)≤k by exact_mod_cast hk]
  refine mural.split (by norm_num) mural_bounded (by norm_num) short_control
    (close_recoil he hu) (by norm_num) (by norm_num) (by norm_num) (late_cost k) ha hb ?_ b
  intro e
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < (186/10)/allowance 89 k),
    div_mul_eq_mul_div,div_le_iff₀ he]
  linarith [hc e]

end QXY.Mosaic
