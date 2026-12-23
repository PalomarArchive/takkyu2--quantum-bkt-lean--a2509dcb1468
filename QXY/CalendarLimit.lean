module

public import QXY.Restore
public import QXY.ClockLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded calendar observable can be evaluated on distinct grids before sending the mesh to zero. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {t b : ℝ}

theorem record_sum (d l : ℕ) (t : ℝ) (g : Schedule d I → ℝ) :
    orderedLevel t g l = poisson t l * uniform (Times d l)
      (fun v => ∑ u : Fin l → I, g (record u v)) := by
  rw [orderedLevel,Mean.total (uniform (Times d l))
    (fun u v => g (record u v))]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  exact uniform_equiv (QXY.Ray.allot d u) (fun τ => g (assign d I ⟨hits u,τ⟩))

theorem calendar_limit (ht : 0 ≤ t) (g : ∀ d, Schedule d I → ℝ) (v : ℕ → ℝ)
    (hg : ∀ d s, 0 ≤ g d s) (hb : ∀ d s, g d s ≤ b)
    (he : ∀ l, ∀ d ≥ l, ∀ p : Times d l, Function.Injective p →
      (∑ u : Fin l → I, g d (record u p)) = v l) :
    Tendsto (fun d => ∑' s, law t s * g d s) atTop (𝓝 (∑' l, poisson t l * v l)) := by
  have hlim (l : ℕ) : Tendsto (fun d => orderedLevel t (g d) l) atTop
      (𝓝 (poisson t l * v l)) := by
    simp only [record_sum]
    exact Tendsto.const_mul _ (distinct_average (l := l)
      (fun d p => ∑ u : Fin l → I, g d (record u p)) _ (∑ _ : Fin l → I, b)
      (fun d p => sum_nonneg fun _ _ => hg _ _) (fun d p => sum_le_sum fun _ _ => hb _ _) (he l))
  have hh : Summable (fun l => poisson (t*Fintype.card I) l * b) :=
    (Real.summable_pow_div_factorial _).mul_right b
  have hl := tendsto_tsum_of_dominated_convergence
    (f := fun d => orderedLevel t (g d))
    (g := fun l => poisson t l*v l) hh hlim (Eventually.of_forall fun d l => by
      rw [Real.norm_eq_abs]
      exact ordered_bound ht (hg d) (hb d) l)
  exact hl.congr fun d => (ordered_levels (g := g d)
    ((law_weight ht d).test (hg d) (hb d)).sum).tsum_eq

end QXY.Mark
