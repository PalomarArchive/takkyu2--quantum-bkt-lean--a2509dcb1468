module

public import QXY.InitialLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rate-three integer comparison satisfies all the square trial estimates. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}
variable {M : Ground n} {U V : Device} {E K : ℝ} {t : Chance} {P : Finset (Site n) → ℝ}
variable {G : Rules}
variable {a u a' u' w g E' K' : ℝ} {H : ℕ} {C : Ground n → Prop}
open QXY.Pulse Real

theorem first_expense :
    2*(5/2)*Real.exp (-2*π*3+3^2*(133/1000)*(120/17)) ≤ firstChance.prob := by
  have hp : (3500:ℝ) ≤ Real.exp 10 := by
    refine le_trans (b:=(27/10:ℝ)^10) (by norm_num) ?_
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
      (show 27/10 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 10
    rw [← Real.exp_nat_mul,mul_one,Nat.cast_ofNat] at h
    exact h
  refine le_trans (b:=2*(5/2)*Real.exp (-10)) ?_ ?_
  · gcongr
    linarith [Real.pi_gt_d2]
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  change _ ≤ 1/700 * _
  linarith

theorem prism_opener (M : Ground n) (hM : PrismClass n M) :
    Priced M (120/17) firstChance := by
  obtain ⟨b,rfl⟩ := hM
  intro f ha hb hc
  refine prism.split (by norm_num) prism_bounded (by norm_num) cap_four
    (recoil_eight (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) first_expense ha hb ?_ b
  intro e
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 3 by norm_num)]
  linarith [hc e]

theorem later_expense (k : ℕ) :
    2*(5/2)*Real.exp (-2*π*(18/allowance 89 k)+(18/allowance 89 k)^2*(111/1000)*allowance 89 k) ≤
      (Rough.ticket k).prob := by
  have he : 0 < allowance 89 k := by unfold allowance; positivity
  refine le_trans ?_ (exp_ticket _)
  refine mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_) (by positivity) (by norm_num)
  apply le_of_mul_le_mul_right _ he
  have hh : ((k:ℝ)+3)*allowance 89 k = 89 := mul_div_cancel₀ _ (by positivity)
  rw [show (-2*π*(18/allowance 89 k)+(18/allowance 89 k)^2*(111/1000)*allowance 89 k)*allowance 89 k =
    -2*π*18+18^2*(111/1000) by field_simp]
  linarith [Real.pi_gt_d2]

theorem prism_terms (n : ℕ) : Terms (PrismClass n) payoff 89 firstChance := by
  refine ⟨payoff_pos.le,payoff_le,by norm_num,prism_ends,prism_opener,?_⟩
  rintro k hk M ⟨b,rfl⟩ f ha hb hc
  have he : 0 < allowance 89 k := by unfold allowance; positivity
  have hu : allowance 89 k ≤ 84/10 := by
    rw [allowance,div_le_iff₀ (by positivity)]
    linarith [show (10:ℝ)≤k by exact_mod_cast hk]
  refine prism.split (by norm_num) prism_bounded (by norm_num) cap_two
    (recoil_eight he hu) (by norm_num) (by norm_num) (by norm_num) (later_expense k) ha hb ?_ b
  intro e
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 18/allowance 89 k),
    div_mul_eq_mul_div,div_le_iff₀ he]
  linarith [hc e]

end QXY.Cluster
