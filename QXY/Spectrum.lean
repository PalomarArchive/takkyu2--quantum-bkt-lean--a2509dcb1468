module

public import QXY.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum over the components before choosing the continuous and residual branches. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough Real
variable {I K : Type} [Fintype I] [Fintype K] {d : ℕ}

structure Spectrum (I K : Type) [Fintype K] where
  δ : K → I → ℝ
  v : K → I → ℝ
  a : K → ℝ
  nn : ∀ k, 0 ≤ a k
  nz : ∃ k, 0 < a k
  pos : ∀ k i, 0 < δ k i

namespace Spectrum

variable (S : Spectrum I K) {t : I → ℝ} {q : ℝ}

def w (x : I → ℝ) := ∑ k, S.a k * bell (S.δ k) (S.v k) x

theorem positive (x : I → ℝ) : 0 < S.w x := by
  obtain ⟨k,hk⟩ := S.nz
  exact sum_pos' (fun j _ => mul_nonneg (S.nn _) (Real.exp_pos _).le)
    ⟨k,mem_univ _,mul_pos hk (Real.exp_pos _)⟩

theorem cost (ht : t ≠ 0) (k : K) : 0 < measure (S.δ k) t := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  exact sum_pos' (fun _ _ => mul_nonneg (S.pos ..).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos (S.pos ..) (sq_pos_of_ne_zero hi)⟩

variable (ht : t ≠ 0) (hq : ∀ k, recoil (measure (S.δ k) t) ≤ q) (hu : q < 1/4)

include ht hq hu

theorem sums (x : I → ℝ) :
    HasSum (fun j : ℤ => S.w (x+j • t))
      (∑ k, S.a k * comb (bell (S.δ k) (S.v k)) t x) :=
  hasSum_sum (s := univ) (f := fun k (j : ℤ) => S.a k * bell (S.δ k) (S.v k) (x+j • t))
    fun k _ => ((profile_law (S.cost ht k) (hq k) hu (S.v k)).sum x).mul_left _

theorem split_sum (x : I → ℝ) :
    comb S.w t x = ∑ k, S.a k * comb (bell (S.δ k) (S.v k)) t x :=
  (S.sums ht hq hu x).tsum_eq

theorem law : LineLaw S.w t (1-4*q) := by
  refine ⟨S.positive,by linarith,fun x => ?_,fun x u => ?_⟩
  · rw [S.split_sum ht hq hu]
    obtain ⟨j,hj⟩ := S.nz
    exact sum_pos' (fun k _ => mul_nonneg (S.nn _)
      ((profile_law (S.cost ht k) (hq k) hu _).mass x).le)
      ⟨j,mem_univ _,mul_pos hj ((profile_law (S.cost ht j) (hq j) hu _).mass x)⟩
  rw [S.split_sum ht hq hu,S.split_sum ht hq hu,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((profile_law (S.cost ht k) (hq k) hu _).near x u) (S.nn _)

theorem split_offset [NeZero d] (x : I → ℝ) :
    offset (d := d) S.w t x =
      ∑ k, S.a k * offset (d := d) (bell (S.δ k) (S.v k)) t x := by
  simp only [offset,S.split_sum ht hq hu,gridMean,mul_sub,sum_sub_distrib]
  rw [sum_comm]
  congr 1
  rw [sum_div]
  exact sum_congr rfl fun k _ => by rw [← mul_sum,mul_div_assoc]

end Spectrum

end QXY.Pulse
