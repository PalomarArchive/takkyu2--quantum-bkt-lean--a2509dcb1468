module

public import QXY.CutoffNumbers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform relative loss on incident sets of up to 202 events. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

namespace Field

variable (F : Field I) {R : ℝ}

def small (S : Finset I) := takeSmall (1/2) F.weight 159 S

theorem nonnegative (A : Finset I) : 0 ≤ F.weight A :=
  prod_nonneg fun _ _ => Real.sqrt_nonneg _

set_option exponentiation.threshold 512 in
theorem relative (hn : F.narrow) (hs : S.card ≤ 202) :
    (1-1/1000000000)*F.weight S ≤ F.small S ∧ F.small S ≤ F.weight S := by
  have h : S.card ≤ 352 := by omega
  refine ⟨?_,small_upper (F.full_box hn) (by norm_num) main_room h⟩
  have he := small_lower (F.full_box hn) (by norm_num) main_room main_penalty h
  have hc : (43/20:ℝ)^S.card ≤ 3^(159+1:ℕ)/1000000000 :=
    (pow_le_pow_right₀ (by norm_num) hs).trans (by norm_num)
  have hf := he.trans (mul_le_mul_of_nonneg_left hc (F.nonnegative S))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^(159+1:ℕ))
  unfold small
  linarith only [hf]

theorem very_long (hn : F.narrow) (hs : 1230 ≤ S.card) :
    F.small S ≤ (151/200:ℝ)^S.card := by
  have he := small_tail (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 59/100)
    (f := F.weight) (K := 159) (fun _ h => (F.short_cap hn h).2) (show (1:ℝ) ≤ 8 by norm_num) S
  refine he.trans ?_
  rw [← le_div_iff₀ (by positivity),← div_pow]
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
  rw [← pow_mul,← pow_mul]
  let r : ℝ := (151/200)/(1/2+59/100/8)
  have hh : (8:ℝ)^3 ≤ r^23 := by norm_num [r]
  refine le_trans ?_ (pow_le_pow_right₀ (show (1:ℝ) ≤ r by norm_num [r])
    (show 23*159 ≤ S.card*3 by omega))
  rw [show 159*3=3*159 by norm_num,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) hh _

end Field

end QXY.Mark
