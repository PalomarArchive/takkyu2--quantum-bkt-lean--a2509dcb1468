module

public import QXY.Clocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from the product of clock grids to an average at fixed word length. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} {t : ℝ}

def conditioned (g : Schedule d I → ℝ) (k : I → ℕ) :=
  uniform (Timed d k) (fun v => g (assign d I ⟨k,v⟩))

def orderedLevel (t : ℝ) (g : Schedule d I → ℝ) (l : ℕ) :=
  poisson t l * ∑ u : Fin l → I, conditioned g (hits u)

theorem assign_sum (k : I → ℕ) (g : Schedule d I → ℝ) (t : ℝ) :
    HasSum (fun v => law t (assign d I ⟨k,v⟩) * g (assign d I ⟨k,v⟩))
      (packet t k * conditioned g k) := by
  have hs := hasSum_fintype
    (fun v : Timed d k => law t (assign d I ⟨k,v⟩) * g (assign d I ⟨k,v⟩))
  refine hs.summable.hasSum_iff.mpr (hs.tsum_eq.trans ?_)
  simp only [law_assign,← mul_sum]
  rw [div_mul_eq_mul_div,mul_div_assoc]
  rfl

theorem clock_disintegrate {g : Schedule d I → ℝ}
    (h : Summable fun s => law t s * g s) :
    HasSum (fun k => packet t k * conditioned g k) (∑' s, law t s * g s) :=
  ((assign d I).hasSum_iff.mpr h.hasSum).sigma (fun k => assign_sum k g t)

theorem ordered_levels {g : Schedule d I → ℝ} (h : Summable fun s => law t s * g s) :
    HasSum (orderedLevel t g) (∑' s, law t s * g s) := by
  have hw := clock_disintegrate h
  have hh := group_volume hw.summable
  rw [hw.tsum_eq] at hh
  exact hh.congr_fun (fun l => (multinomial t (conditioned g) l).symm)

theorem poisson_nn (ht : 0 ≤ t) (k : ℕ) : 0 ≤ poisson t k := by
  unfold poisson
  positivity

theorem ordered_bound {g : Schedule d I → ℝ} {C : ℝ} (ht : 0 ≤ t)
    (hg : ∀ s, 0 ≤ g s) (hb : ∀ s, g s ≤ C) (l : ℕ) :
    |orderedLevel t g l| ≤ poisson (t * Fintype.card I) l * C := by
  have hn : ∀ k, 0 ≤ conditioned g k :=
    fun k => (uniform (Timed d k)).nonneg (fun v => hg (assign d I ⟨k,v⟩))
  have hh : ∀ k, conditioned g k ≤ C :=
    fun k => ((uniform (Timed d k)).mono (f := fun v => g (assign d I ⟨k,v⟩))
      (g := fun _ => C) (fun _ => hb _)).trans_eq (Mean.const _ C)
  rw [orderedLevel,abs_of_nonneg (mul_nonneg (poisson_nn ht _) (sum_nonneg fun _ _ => hn _))]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => hh (hits u)))
    (poisson_nn ht l)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
  simp only [poisson,mul_pow,Nat.cast_pow]
  ring

end QXY.Ray
