module

public import QXY.CropShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformly bounded correction of a small relative loss in the fair-site average. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray
variable {I : Type}

def gain (a b : ℝ) :=
  if (1-1/1000000000)*a ≤ b ∧ 0 < b ∧ b ≤ a then a/b else 1

theorem gain_range (a b : ℝ) : 1 ≤ gain a b ∧ gain a b ≤ 1+1/320000000 := by
  rw [gain]; split
  next h =>
    refine ⟨(one_le_div h.2.1).mpr h.2.2,(div_le_iff₀ h.2.1).mpr ?_⟩
    linarith [h.1,h.2.1]
  norm_num

theorem gain_cost {a b : ℝ} (h : b ≤ a) : gain a b * b ≤ a := by
  rw [gain]; split
  next he => rw [div_mul_cancel₀ _ he.2.1.ne']
  rwa [one_mul]

theorem gain_complete {a b : ℝ} (ha : 0 ≤ a)
    (h : (1-1/1000000000)*a ≤ b ∧ b ≤ a) : gain a b * b = a := by
  rcases lt_or_ge 0 b with hb|hb
  · rw [gain,ite_eq_left ⟨h.1,hb,h.2⟩,div_mul_cancel₀ _ hb.ne']
  rw [show b = 0 by linarith [h.1],mul_zero]
  linarith [h.1]

def boost (F : Field I) (S : Finset I) := gain (F.weight S) (F.paid S)

theorem boost_bot (F : Field I) (S : Finset I) : 1 ≤ boost F S := (gain_range ..).1

theorem boost_top (F : Field I) (S : Finset I) :
    boost F S ≤ 1+1/320000000 := (gain_range ..).2

theorem boost_exact (F : Field I) (hn : F.narrow) (S : Finset I) (hs : S.card ≤ 202) :
    boost F S * F.paid S = F.weight S := by
  rw [boost,F.paid_eq hn]
  exact gain_complete (F.nonnegative _) (F.relative hn hs)

theorem fair_scalar (S : Finset I) (a : ℝ) (f : Finset I → ℝ) :
    fair S (fun A => a*f A) = a*fair S f := by
  rw [fair,fair,← mul_sum,mul_left_comm]

theorem portion_bound (F : Field I) (S A : Finset I) :
    boost F S * F.portion A ≤ (3/2:ℝ)^800 := by
  have hh := mul_le_mul (boost_top F S) (F.portion_bound A) (F.portion_nn _) (by norm_num)
  refine hh.trans ?_
  refine le_trans ?_ (pow_le_pow_right₀ (show (1:ℝ) ≤ 3/2 by norm_num)
    (show 159+1 ≤ 800 by decide))
  rw [pow_succ (3/2:ℝ) 159,mul_comm _ (3/2:ℝ)]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by norm_num)

end QXY.Mark
