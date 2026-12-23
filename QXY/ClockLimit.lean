module

public import QXY.Collisions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At fixed finite alphabet and fixed time the schedule expectation converges to the full word expansion. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {t b : ℝ} {g : List I → ℝ}

def wordLevel (t : ℝ) (g : List I → ℝ) (l : ℕ) :=
  poisson t l * ∑ u : Fin l → I, g (List.ofFn u)

def output (t : ℝ) (g : List I → ℝ) (d : ℕ) :=
  ∑' s : Schedule d I, law t s * g (reading s)

theorem grid_identity (d l : ℕ) (t : ℝ) (g : List I → ℝ) :
    orderedLevel t (fun s : Schedule d I => g (reading s)) l =
      poisson t l * uniform (Times d l)
        (fun v => ∑ u : Fin l → I, g (reading (record u v))) := by
  rw [orderedLevel,Mean.total (uniform (Times d l))
    (fun u v => g (reading (record u v)))]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  exact uniform_equiv (allot d u)
    (fun τ => g (reading (assign d I ⟨hits u,τ⟩)))

theorem level_limit (t : ℝ) (hg : ∀ u, 0 ≤ g u) (hb : ∀ u, g u ≤ b) (l : ℕ) :
    Tendsto (fun d => orderedLevel t (fun s : Schedule d I => g (reading s)) l)
      atTop (𝓝 (wordLevel t g l)) := by
  simp only [grid_identity,wordLevel]
  refine Tendsto.const_mul _ (distinct_average (l := l)
    (fun d v => ∑ u : Fin l → I, g (reading (record u v)))
    _ (∑ _ : Fin l → I, b) ?_ ?_ ?_)
  · exact fun _ _ => sum_nonneg fun _ _ => hg _
  · exact fun _ _ => sum_le_sum fun _ _ => hb _
  exact fun _ hd v hv => ordered_sum g v hd hv

theorem clock_limit (ht : 0 ≤ t) (hg : ∀ u, 0 ≤ g u) (hb : ∀ u, g u ≤ b) :
    Tendsto (output t g) atTop (𝓝 (∑' l, wordLevel t g l)) := by
  have hh : Summable (fun l => poisson (t*Fintype.card I) l * b) :=
    (Real.summable_pow_div_factorial _).mul_right b
  have hl := tendsto_tsum_of_dominated_convergence
    (f := fun d => orderedLevel t (fun s : Schedule d I => g (reading s)))
    (g := wordLevel t g) hh (level_limit t hg hb) (Eventually.of_forall fun d l => by
      rw [Real.norm_eq_abs]
      exact ordered_bound ht (fun _ => hg _) (fun _ => hb _) l)
  refine hl.congr (fun d => ?_)
  exact (ordered_levels (g := fun s : Schedule d I => g (reading s))
    ((law_weight (I := I) ht d).test (fun _ => hg _) (fun _ => hb _)).sum).tsum_eq

end QXY.Ray
