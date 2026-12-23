module

public import QXY.PixelWind
public import QXY.PixelCost
public import QXY.StartLaw
public import QXY.FirstTest
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform replacement probabilities for a product of two-width pixels. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray QXY.Pulse Real

def ticket (k : ℕ) : Chance where
  prob := ((2:ℝ)^k)⁻¹
  lo := by positivity
  hi := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

def limitEnergy (k : ℕ) : ℝ := 126/((k:ℝ)+3)

def payoff : ℝ := Real.exp (-18*(337/1000))

def PrismClass (n : ℕ) (M : Ground n) :=
  ∃ r, M = prism.system n r

def opening : Chance := ⟨27/100000000,by norm_num,by norm_num⟩

variable {n k : ℕ} {E : ℝ} {M : Ground n}

theorem payoff_pos : 0 < payoff := Real.exp_pos _
theorem payoff_le : payoff ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)

theorem prism_ends (M : Ground n) (hM : PrismClass n M) : Ends M payoff := by
  obtain ⟨r,rfl⟩ := hM
  exact prism.finish (by norm_num) prism_bounded r

theorem exp_ticket (k : ℕ) :
    8*Real.exp (-(7/10)*((k:ℝ)+3)) ≤ (ticket k).prob := by
  have he : 2 ≤ Real.exp (7/10) := by
    rw [← Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have h := pow_le_pow_left₀ (by norm_num) he (k+3)
  rw [← Real.exp_nat_mul] at h
  push_cast at h
  rw [neg_mul,Real.exp_neg]
  change 8 * _ ≤ ((2:ℝ)^k)⁻¹
  rw [← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),← div_eq_inv_mul,le_div_iff₀ (by positivity),
    mul_comm 8,mul_comm (7/10)]
  norm_num [pow_add] at h
  linarith

theorem recoil_six (hp : 0 < E) (he : E ≤ 6) :
    recoil (337/1000*E) ≤ 1/100 := by
  rw [recoil,neg_mul,Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  refine le_trans (b:=Real.exp (48/10)) ?_ (Real.exp_le_exp.mpr ?_)
  · exact exp_raise (k:=128) (by decide) (by norm_num) (by norm_num)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [pi_gt_d2]

theorem initial_cost :
    2*(21/10)*Real.exp (-2*π*4+4^2*(133/1000)*4) ≤ opening.prob := by
  have hh : (16000000:ℝ) ≤ Real.exp (2*π*4-4^2*(133/1000)*4) := by
    refine le_trans (b:=Real.exp (↑(16:ℕ)*1+6/10)) ?_
      (Real.exp_le_exp.mpr (by push_cast; linarith [pi_gt_d2]))
    rw [Real.exp_add,Real.exp_nat_mul]
    exact le_trans (b:=(2718/1000:ℝ)^16*(181/100)) (by norm_num)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
        (exp_raise (k:=64) (by decide) (by norm_num) (by norm_num)) (by norm_num) (by positivity))
  rw [show -2*π*4+4^2*(133/1000)*4 = -(2*π*4-4^2*(133/1000)*4) by ring,
    Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),opening]
  norm_num
  linarith

theorem prism_initial (M : Ground n) (hM : PrismClass n M) : Pays M 4 opening := by
  obtain ⟨r,rfl⟩ := hM
  intro t ht he hl
  refine prism.split (by norm_num) prism_bounded (by norm_num) cap_four
    (recoil_six (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) initial_cost ht he ?_ r
  intro e
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  rcases hl e with h|h <;> linarith

theorem recoil_eight (hp : 0 < E) (he : E ≤ 84/10) :
    recoil (337/1000*E) ≤ 1/25 := by
  rw [recoil,neg_mul,Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  refine le_trans (b:=Real.exp (34/10)) ?_ (Real.exp_le_exp.mpr ?_)
  · exact exp_raise (k:=128) (by decide) (by norm_num) (by norm_num)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [pi_gt_d2]


theorem budget_cost (hp : 0 < E) (hk : E = limitEnergy k) :
    2*(5/2)*Real.exp (-2*π*(28/E)+(28/E)^2*(111/1000)*E) ≤ (ticket k).prob := by
  refine le_trans ?_ (exp_ticket _)
  refine mul_le_mul (by norm_num) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
  have he : E*((k:ℝ)+3) = 126 := (eq_div_iff (by positivity)).mp hk
  apply le_of_mul_le_mul_right _ hp
  rw [show (-2*π*(28/E)+(28/E)^2*(111/1000)*E)*E =
      -2*π*28+28^2*(111/1000) by field_simp]
  linarith [pi_gt_d2]

theorem prism_pays (hk : 12 ≤ k) (M : Ground n) (hM : PrismClass n M) :
    Pays M (limitEnergy k) (ticket k) := by
  obtain ⟨r,rfl⟩ := hM
  intro t ht he hl
  have hp : 0 < limitEnergy k := by unfold limitEnergy; positivity
  have hv : limitEnergy k ≤ 84/10 := by
    rw [limitEnergy,div_le_iff₀ (by positivity)]
    linarith [show (12:ℝ) ≤ k by exact_mod_cast hk]
  have hn : limitEnergy k ≠ 4 := by
    rw [limitEnergy,ne_eq,div_eq_iff (by positivity)]
    intro h
    have ha : 2*(k:ℝ) = 57 := by linarith
    have : 2*k = 57 := by exact_mod_cast ha
    omega
  refine prism.split (by norm_num) prism_bounded (by norm_num) cap_two
    (recoil_eight hp hv) (by norm_num) (by norm_num) (by norm_num)
    (budget_cost hp rfl) ht he ?_ r
  intro e
  have h₁ := (hl e).resolve_right fun h => hn h.1
  rw [abs_mul,abs_of_pos (show 0 < 28/limitEnergy k by positivity),
    div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith

end QXY.Rough
