module

public import QXY.PolarCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Row-sum bounds for the genuine short-time heat kernel. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Filter Topology

variable {n m d : ℕ} {p : Settings}

def rowRead (p : Settings) (σ : State m n) (d : ℕ) :=
  ∑' s : Script n d, law p.t s * ∑ τ, physical σ τ s

theorem row_summable (p : Settings) (σ : State m n) (d : ℕ) :
    Summable (fun s : Script n d => law p.t s * ∑ τ, physical σ τ s) :=
  ((law_weight p.positive.le d).test (fun _ => sum_nonneg fun _ _ => phys_nn ..)
    (fun s => (physical_bound σ s).trans
      (prod_le_one₀ (fun _ _ => path_nn ..) (fun _ _ => path_le ..)))).sum

theorem row_limit (p : Settings) (σ : State m n) :
    Tendsto (rowRead p σ) atTop (𝓝 (∑ τ, evol m n (sliceTime p m) σ τ)) := by
  have ht (τ : State m n) :
      Tendsto (fun d => ∑' s : Script n d, law p.t s * physical σ τ s)
        atTop (𝓝 (evol m n (sliceTime p m) σ τ)) := by
    have he := output_limit p σ τ (fun _ => True)
    unfold output at he
    simp only [gateTest,read_normalized,bit_true trivial,mul_one,
      (step_sum (slice_pos p m).le σ τ).tsum_eq] at he
    exact he
  refine (tendsto_finsetSum univ (fun τ _ => ht τ)).congr fun d => ?_
  unfold rowRead
  simp only [mul_sum]
  exact (Summable.tsum_finsetSum (f := fun τ (s : Script n d) => law p.t s * physical σ τ s)
    (fun τ _ => ((law_weight p.positive.le d).test (phys_nn σ τ) (phys_le σ τ)).sum)).symm

theorem all_row (p : Settings) (σ : State m n) :
    ∑ τ, evol m n (sliceTime p m) σ τ ≤ Real.exp (4*p.t*vol n) := by
  refine le_of_tendsto (row_limit p σ) (Eventually.of_forall fun d => ?_)
  refine hasSum_le (fun s => ?_) (row_summable p σ d).hasSum (law_total p d n)
  exact mul_le_of_le_one_right ((law_weight p.positive.le d).nn s)
    ((physical_bound σ s).trans (prod_le_one₀ (fun _ _ => path_nn ..) (fun _ _ => path_le ..)))

theorem polar_row (hl : Large p m) {σ : State m n} (hσ : AllFar σ) :
    ∑ τ, evol m n (sliceTime p m) σ τ ≤ Real.exp (33/10*p.t*vol n) := by
  refine le_of_tendsto (row_limit p σ) (Eventually.of_forall fun d => ?_)
  refine le_trans ?_ (masks_paid p d n)
  exact (row_summable p σ d).tsum_le_tsum (cold_payment hl hσ)
    (summable_sum (f := fun B s => chilled p B s) (fun B _ => (chilled_sum p B d).summable))

end QXY.Ray
