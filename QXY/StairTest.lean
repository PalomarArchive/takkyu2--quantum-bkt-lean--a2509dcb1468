module

public import QXY.TailCharge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer step heights give an exact certificate after clearing one common denominator. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

variable {a h : ℝ} {k t D j b L K : ℕ} {l : List ℕ}

def ReadySteps (a h : ℝ) (t D : ℕ) : ℕ → List ℕ → Prop
  | k, [] => k ≤ D
  | k, j :: l => (j/1000:ℝ)^2 ≤ 1-(a+h*((k:ℝ)+t))^2 ∧ ReadySteps a h t D (k+t) l

def levels (t D : ℕ) : ℕ → List ℕ → ℕ
  | k, [] => 625^(D-k)
  | k, j :: l => j^t*levels t D (k+t) l

theorem ReadySteps.fit (hl : ReadySteps a h t D k l) : k ≤ D := by
  induction l generalizing k with
  | nil => exact hl
  | cons j l ih =>
    rw [ReadySteps] at hl
    exact (Nat.le_add_right k t).trans (ih hl.2)

theorem step_levels (hl : ReadySteps a h t D k l) :
    SlopeFloor a h (5/8) D k ((levels t D k l:ℝ)/1000^(D-k)) := by
  induction l generalizing k with
  | nil =>
    rw [levels,Nat.cast_pow,Nat.cast_ofNat,← div_pow,show (625:ℝ)/1000 = 5/8 by norm_num,← one_mul ((5/8:ℝ)^_)]
    exact floor_last (by norm_num) hl.fit
  | cons j l ih =>
    rw [ReadySteps] at hl
    have hp := hl.2.fit
    have he : (↑(levels t D k (j::l)):ℝ) / 1000^(D-k) =
        (j/1000:ℝ)^t * (levels t D (k+t) l / (1000^(D-(k+t)):ℝ)) := by
      rw [levels,Nat.cast_mul,Nat.cast_pow,div_pow,div_mul_div_comm,← pow_add]
      rw [show t+(D-(k+t))=D-k by omega]
    rw [he]
    intro I F S e t₁ c h₀ h₁ h₂ h₃
    exact floor_step (by positivity) hp hl.1 (ih hl.2) c h₀ h₁ h₂ h₃

theorem clock_test {P : Budget} {H : Fund P} (hu : H.u = 1/2) (hk : P.K ≤ L)
    (ht : D.descFactorial P.K * 1000^D ≤ b * ((2:ℕ)^(D-L) * L.descFactorial P.K)) :
    H.ratio L D ≤ (b:ℝ)/1000^D := by
  have hc : (0:ℝ) < L.descFactorial P.K := by exact_mod_cast Nat.descFactorial_pos.mpr hk
  rw [Fund.ratio,hu,div_pow,one_pow,← mul_div_assoc,mul_one,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast ht

theorem fee_test_binom {r : ℕ}
    (ht : r.factorial*(2^b * 1000^r) ≤ K.descFactorial r*j^r) :
    (2:ℝ)^b ≤ (K.choose r:ℝ)*(j/1000:ℝ)^r := by
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc r.factorial (K.choose r)] at ht
  exact_mod_cast Nat.le_of_mul_le_mul_left ht (Nat.factorial_pos _)

end QXY.Polar
