module

public import QXY.PixelUnit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Enclose a negative exponential between two rational bounds and square sixty-four times. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}

namespace Window

def tiny (a b : ℕ) : Window :=
  ⟨sample ((b-a)*unit) b,sample (b*unit) (b+a)+1⟩

theorem tiny_holds (a : ℕ) (hb : 0 < b) : (tiny a b).Holds (exp (-(a:ℝ)/b)) := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hu := unit_pos
  constructor
  · apply (round hb).1.trans
    rw [Nat.cast_mul,mul_div_right_comm,mul_div_cancel_right₀ _ hu.ne']
    rcases le_total a b with h|h
    · rw [Nat.cast_sub h,sub_div,div_self hp.ne']
      rw [neg_div]
      linarith [add_one_le_exp (-((a:ℝ)/b))]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    exact (exp_pos _).le
  apply le_trans _ (round (Nat.add_pos_left hb a)).2
  rw [Nat.cast_mul,mul_div_right_comm,mul_div_cancel_right₀ _ hu.ne',Nat.cast_add,neg_div,
    exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((a:ℝ)/b)) hp.le
  rw [mul_add,mul_div_cancel₀ _ hp.ne'] at h
  linarith

def amplify (A : Window) : ℕ → Window
  | 0 => A
  | n+1 => let B := amplify A n; B.times B

theorem amplify_holds {A : Window} (ha : A.Holds (exp x)) (n : ℕ) :
    (amplify A n).Holds (exp (2^n*x)) := by
  induction n with
  | zero => simpa [amplify] using ha
  | succ n ih =>
    rw [show 2^(n+1)*x=2^n*x+2^n*x by ring,exp_add]
    exact ih.times ih

def negExp (a b : ℕ) := amplify (tiny a (b*2^64)) 64

theorem negExp_holds (a : ℕ) (hb : 0 < b) : (negExp a b).Holds (exp (-(a:ℝ)/b)) := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have h := amplify_holds (tiny_holds a (Nat.mul_pos hb (show 0 < 2^64 by positivity))) 64
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (2:ℝ)^64*(-(a:ℝ)/(b*2^64))= -a/b by field_simp] at h
  exact h
end Window

end QXY.Mosaic
