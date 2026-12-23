module

public import QXY.EdgePos
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Algebra of the difference variable at one bond. Exchange of sheets is a sign,
and opposite quarter turns are signed permutations of the two colors. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Complex

namespace QXY

variable {D : Type} [Fintype D]

def mode (a b : Bool) (A B : Mat D ℂ) := if a then chirality b • (A-B) else A+B

def reflectSign (s a : Bool) : ℂ := if s = true ∧ a = true then -1 else 1

def rotateSign (s a : Bool) : ℂ := if s = true ∧ a = false then -1 else 1

def opposite (s b j : Bool) : ℂ := if s then if j then -chirality b else chirality b else 1

theorem chirality_mul (b : Bool) : chirality b * chirality (!b) = 1 := by
  cases b <;> simp [chirality,I_mul_I]

theorem chirality_flip (b : Bool) : chirality (!b) = -chirality b := by
  cases b <;> simp [chirality]

theorem mode_diag (b : Bool) (A B C D' : Mat D ℂ) :
    mode true b A B * mode true (!b) C D' = (A-B)*(C-D') := by
  rw [mode,mode,ite_eq_left rfl,ite_eq_left rfl,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    chirality_mul,one_smul]

theorem mode_reflect (s b : Bool) (R S : Bool → Mat D ℂ) :
    ∑ a, reflectSign s a • ((1/2:ℂ) • (mode a b (R false) (R true) *
       mode a (!b) (S false) (S true))) =
      ∑ j, R j * S (switchSheet s j) := by
  rw [Fintype.sum_bool,Fintype.sum_bool,mode_diag]
  cases s <;> simp only [reflectSign,switchSheet,mode,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,true_and,false_and,ite_false,ite_true,sub_mul,mul_sub,add_mul,mul_add] <;>
    module

theorem mode_rotate (s b : Bool) (R S : Bool → Mat D ℂ) :
    ∑ a, rotateSign s a • ((1/2:ℂ) • (mode a b (R false) (R true) *
       mode (switchSheet s a) (!b) (S false) (S true))) =
      ∑ j, opposite s b j • (R j * S j) := by
  cases s
  · simpa [rotateSign,reflectSign,switchSheet,opposite] using mode_reflect false b R S
  rw [Fintype.sum_bool,Fintype.sum_bool]
  simp only [rotateSign,switchSheet,opposite,mode,Bool.not_true,Bool.not_false,
    Bool.true_eq_false,Bool.false_eq_true,ite_false,ite_true,true_and,chirality_flip,
    Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,add_mul,mul_add]
  module

theorem mode_switch (s b : Bool) (R S : Bool → Mat D ℂ) :
    ∑ a, (1/2:ℂ) • (mode a b (R false) (R true) *
       mode (switchSheet s a) (!b) (S false) (S true)) =
      ∑ j, opposite s b j • (R j * S (switchSheet s j)) := by
  cases s
  · simpa [reflectSign,switchSheet,opposite] using mode_reflect false b R S
  rw [Fintype.sum_bool,Fintype.sum_bool]
  simp only [switchSheet,opposite,mode,Bool.not_true,Bool.not_false,ite_false,ite_true,
    Bool.false_eq_true,chirality_flip,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,add_mul,mul_add]
  module

end QXY
