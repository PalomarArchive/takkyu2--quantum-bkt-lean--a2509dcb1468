module

public import QXY.UnitClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ordered triple estimate survives arbitrary contractions of its columns. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

theorem unit_prod (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

theorem tri_line (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    x*z + y*z - x*y ≤ 1 := by
  rw [abs_le] at hx hy hz
  rcases le_total 0 (x+y) with h|h
  · linarith [mul_nonneg h (sub_nonneg.mpr hz.2),mul_nonneg
      (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]
  linarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ z+1 by linarith),
    mul_nonneg (show 0 ≤ x+1 by linarith) (show 0 ≤ y+1 by linarith)]

namespace Pattern

variable (h : Pattern S b e) {k : I}
include h

theorem twist (hf : ∀ i ∈ S, |f i| ≤ 1) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    f j*b i j*(f k*b i k) + f i*b j i*(f k*b j k) + f i*b k i*(f j*b k j) ≤ 1 := by
  have ha (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) : |f j*b i j| ≤ 1 :=
    unit_prod (hf j hj) (h.bounded _ hi _ hj)
  by_cases h₁ : i = j
  · subst j
    simp only [h.diag i hi,mul_zero,zero_mul,zero_add]
    exact (le_abs_self _).trans (unit_prod (ha k hk i hi) (ha k hk i hi))
  by_cases h₂ : i = k
  · subst k
    simp only [h.diag i hi,mul_zero,zero_mul,zero_add,add_zero]
    exact (le_abs_self _).trans (unit_prod (ha j hj i hi) (ha j hj i hi))
  by_cases h₃ : j = k
  · subst k
    simp only [h.diag j hj,mul_zero,add_zero]
    exact (le_abs_self _).trans (unit_prod (ha i hi j hj) (ha i hi j hj))
  let a := b i j*b i k
  let c := b j i*b j k
  let g := b k i*b k j
  have hz : a*c*g = -1 := by
    rw [show a*c*g=(b i j*b j i)*(b i k*b k i)*(b j k*b k j) by unfold a c g; ring,
      h.off _ hi _ hj h₁,h.off _ hi _ hk h₂,h.off _ hj _ hk h₃]
    rw [show -(e i*e j) * -(e i*e k) * -(e j*e k) = -((e i)^2*(e j)^2*(e k)^2) by ring,
      h.unit _ hi,h.unit _ hj,h.unit _ hk]
    norm_num
  have aa : |a| ≤ 1 := unit_prod (h.bounded _ hi _ hj) (h.bounded _ hi _ hk)
  have ac : |c| ≤ 1 := unit_prod (h.bounded _ hj _ hi) (h.bounded _ hj _ hk)
  have ag : |g| ≤ 1 := unit_prod (h.bounded _ hk _ hi) (h.bounded _ hk _ hj)
  have hg : |g| = 1 := le_antisymm ag (by
    have he := mul_le_of_le_one_left (abs_nonneg g) (unit_prod aa ac)
    rwa [← abs_mul,hz,abs_neg,abs_one] at he)
  have he : a*c = -g := by
    have hs : g^2 = 1 := by rw [← sq_abs,hg,one_pow]
    rw [show a*c = a*c*g*g by rw [mul_assoc (a*c) g g,← sq g,hs,mul_one],hz,neg_one_mul]
  have ht := tri_line (unit_prod (hf j hj) aa) (unit_prod (hf i hi) ac) (hf k hk)
  rw [show f j*a*(f i*c) = f j*f i*(a*c) by ring,he] at ht
  unfold g c a at ht
  linarith only [ht]

end Pattern

end QXY.Cascade
