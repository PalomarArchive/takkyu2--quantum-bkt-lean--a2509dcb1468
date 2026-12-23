module

public import QXY.FilmPoisson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exponential charge in the absolute current, for the comparison with the complete Poisson sum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

open Window

def dayLoss (j : ℕ) : ℝ := 1/50000000+1/10^13*(16/5:ℝ)^j
def portion (j : ℕ) := max 0 (1-dayLoss j)
def cut (j : ℕ) := (26-j)/2

theorem loss_nn (j : ℕ) : 0 ≤ dayLoss j := by unfold dayLoss; positivity
theorem portion_nn (j : ℕ) : 0 ≤ portion j := le_max_left ..
theorem portion_le (j : ℕ) : portion j ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (loss_nn _))

theorem empty_portion (hj : 26 ≤ j) : portion j = 0 := by
  have hg := pow_le_pow_right₀ (show (1:ℝ) ≤ 16/5 by norm_num) hj
  rw [portion,max_eq_left]
  unfold dayLoss
  linarith

def portionBox (j : ℕ) :=
  ratio (10^13*5^j-(200000*5^j+16^j)) (10^13*5^j)

theorem portion_ok (j : ℕ) : (portionBox j).Holds (portion j) := by
  have h := ratio_holds (10^13*5^j-(200000*5^j+16^j)) (show 0 < 10^13*5^j by positivity)
  have he (a b d : ℕ) (hd : 0 < d) :
      (↑(a-b:ℕ):ℝ)/d = max 0 ((a-b:ℝ)/d) := by
    rcases le_total a b with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_left
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) (by positivity))]
    rw [Nat.cast_sub h,max_eq_right]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by positivity)
  rw [he _ _ _ (by positivity)] at h
  unfold portionBox portion dayLoss
  push_cast at h
  convert h using 2
  rw [div_pow]; field_simp; ring

def lowBox (j i : ℕ) := ratio (catalog.top j i) (catalog.bot j i)
def highBox (j : ℕ) := ratio (catalog.top j 14 + catalog.t^(j+2*14)) (catalog.bot j 14)

theorem low_ok (j i : ℕ) : (lowBox j i).Holds (catalog.prefixSum j i) := by
  have hp := catalog.bot_pos valid j i
  have h := ratio_holds (catalog.top j i) (show 0 < catalog.bot j i by exact_mod_cast hp)
  rw [← catalog.prefixSum_spec valid,mul_div_cancel_right₀ _ hp.ne'] at h
  exact h

theorem high_ok (j : ℕ) :
    (highBox j).Holds (catalog.prefixSum j 14 + catalog.term j 14) := by
  have hp := catalog.bot_pos valid j 14
  have h := ratio_holds (catalog.top j 14 + catalog.t^(j+2*14))
    (show 0 < catalog.bot j 14 by exact_mod_cast hp)
  rw [Nat.cast_add,Nat.cast_pow,← catalog.prefixSum_spec valid,
    ← catalog.term_spec valid,← add_mul,mul_div_cancel_right₀ _ hp.ne'] at h
  exact h

end QXY.Mosaic
