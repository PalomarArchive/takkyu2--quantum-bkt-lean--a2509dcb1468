module

public import QXY.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An averaged recoil bound suffices pointwise. No label is sampled during the iteration. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough Real
variable {I K : Type} [Fintype I] [Fintype K] {d : ℕ}

namespace Spectrum

variable (S : Spectrum I K) {t : I → ℝ} {a b q p : ℝ}

def Tested (t : I → ℝ) (p : ℝ) :=
  ∀ x, (∑ k, recoil (measure (S.δ k) t) * (S.a k * bell (S.δ k) (S.v k) x)) ≤ p * S.w x

variable (ht : t ≠ 0) (hq : ∀ k, recoil (measure (S.δ k) t) ≤ q) (hu : q < 1/4)
include ht hq hu

theorem test_comb (h : S.Tested t p) (x : I → ℝ) :
    (∑ k, recoil (measure (S.δ k) t) * (S.a k * comb (bell (S.δ k) (S.v k)) t x)) ≤
      p * comb S.w t x := by
  have he := hasSum_sum (s := univ) (f := fun k (j : ℤ) => recoil (measure (S.δ k) t) *
    (S.a k * bell (S.δ k) (S.v k) (x+j • t))) (a := fun k => recoil (measure (S.δ k) t) *
      (S.a k * comb (bell (S.δ k) (S.v k)) t x))
    fun k _ => (((profile_law (S.cost ht k) (hq k) hu (S.v k)).sum x).mul_left _).mul_left _
  exact hasSum_le (fun j => h (x+j • t)) he (((S.law ht hq hu).sum x).mul_left _)

theorem regular (ha : 0 ≤ a) (hc : 2*(1+q^3) ≤ a*(1-3*q))
    (h : S.Tested t p) (h' : 2*a*p ≤ b) : EvenLine S.w t b := by
  intro d _ x
  change |offset (d:=d) S.w t x| ≤ _
  rw [S.split_offset ht hq hu]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_left (S.test_comb ht hq hu h x) ha) ?_))
  · rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [abs_mul,abs_of_nonneg (S.nn _)]
    refine (mul_le_mul_of_nonneg_left
      (profile_bound (S.cost ht k) (hq k) hu ha hc _ _) (S.nn _)).trans_eq ?_
    ring
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (((S.law ht hq hu).mass x).le)

end Spectrum

theorem tangent_recoil {r : ℝ} (hr : 0 < r) (b : ℝ) :
    recoil r ≤ Real.exp (-2*π*b) * Real.exp (b^2*r) := by
  rw [recoil,← Real.exp_add,Real.exp_le_exp]
  field_simp
  linarith [sq_nonneg (π-b*r)]

end QXY.Pulse
