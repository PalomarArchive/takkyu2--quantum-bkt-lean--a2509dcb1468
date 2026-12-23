module

public import QXY.EarlyCrop
public import QXY.DeletionFee
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The accepted clock contribution never exceeds the physical one on the protected strip. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

namespace Field

variable (F : Field I) {R : ℝ}

theorem delete_good (hn : F.narrow) (h₀ : 352 < S.card) (hs : S.card ≤ 1230) :
    1/2 * ∑ i ∈ S, F.weight (S.erase i) ≤ (S.card-(159:ℝ))*F.weight S := by
  have hh := sum_le_sum fun i hi => F.removed hn hs hi
  rw [sum_const,nsmul_eq_mul] at hh
  have hl : 352 ≤ (S.card:ℝ) := by exact_mod_cast h₀.le
  have hu : (S.card:ℝ) ≤ 1230 := by exact_mod_cast hs
  linarith only [hh,mul_le_mul_of_nonneg_right (chord hl hu) (F.nonnegative S)]

theorem covered (hn : F.narrow)
    (he : ∀ i ∈ S, |F.atHop i S| ≤ 131/200) : F.small S ≤ F.weight S := by
  rcases le_total S.card 1230 with hs|hs
  · exact small_extend (by norm_num) (fun _ h => (F.short_cap hn h).1.le)
      (by decide : 159 ≤ 352)
      (fun _ h => small_upper (F.full_box hn) (by norm_num) main_room h)
      (fun _ h₀ h => F.delete_good hn h₀ h) hs
  refine (F.very_long hn hs).trans ?_
  rw [weight,← prod_const]
  apply prod_le_prod₀ (by intros; norm_num)
  intro i hi
  apply Real.le_sqrt_of_sq_le
  have hh := pow_le_pow_left₀ (abs_nonneg _) (he i hi) 2
  rw [sq_abs] at hh
  linarith

end Field

end QXY.Mark
