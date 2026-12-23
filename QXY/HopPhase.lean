module

public import QXY.MarkParams
public import QXY.StarField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered field of a star of incident events. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {m n d : ℕ} {x : Site n} {σ τ : State m n}

abbrev Moment (n : ℕ) := ℝ × Arc n

def inc (x : Site n) (E : Finset (Moment n)) := E.filter fun u => hit x u.2

def advance (m : ℕ) (x : Site n) (u v : Moment n) :=
  (bit (v.1 < u.1) - 1/2 + bit (v.1 = u.1)/2) * jump x v.2 / cap m

theorem advance_le (m : ℕ) (x : Site n) (u v : Moment n) :
    |advance m x u v| ≤ 1/(2*cap m) := by
  have hh := cap_pos m
  rw [advance,abs_div,abs_of_pos hh,abs_mul,← div_div]
  have ha : |bit (v.1 < u.1) - 1/2 + bit (v.1 = u.1)/2| ≤ 1/2 := by
    by_cases h : v.1 = u.1
    · norm_num [bit,h]
    rw [bit_false h,abs_le]
    constructor <;> linarith [bit_nn (v.1 < u.1),bit_le (v.1 < u.1)]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (jump_le _ _)).trans ha) hh.le

def phase (σ τ : State m n) (x : Site n) : Field (Moment n) where
  c := (((σ x).val+(τ x).val:ℝ)/2 - spin m)/cap m
  h := 1/(2*cap m)
  a := advance m x
  zero i := by norm_num [advance,bit]
  abs := advance_le m x
  nn := by have := cap_pos m; positivity

theorem phase_nn (F : Field (Moment n)) (E : Finset (Moment n)) : 0 ≤ F.weight E :=
  prod_nonneg fun _ _ => Real.sqrt_nonneg _

theorem phase_le (F : Field (Moment n)) (E : Finset (Moment n)) : F.weight E ≤ 1 :=
  prod_le_one₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ =>
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg (F.atHop i E)]⟩

end QXY.Mark
