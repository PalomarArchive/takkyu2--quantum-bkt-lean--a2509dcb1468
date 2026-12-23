module

public import QXY.Observe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the exterior to be the rest of the Gibbs trace, with both endpoints summed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix

variable {m n : ℕ} {a c : ℝ}

abbrev EnvIndex (m n : ℕ) := (State m n × State m n) × Term n

def remWt (c : ℝ) (i : EnvIndex m n) := stepEntry c i.1.2 i.1.1 i.2

theorem rem_weight (hc : 0 ≤ c) (m n : ℕ) :
    Weight (remWt (m := m) (n := n) c) := by
  have h (i : EnvIndex m n) : 0 ≤ remWt c i := (step_weight hc ..).nn _
  exact ⟨h,(summable_prod_of_nonneg h).mpr ⟨fun x => (step_weight hc x.2 x.1).sum,
    (hasSum_fintype _).summable⟩⟩

def exterior (m n : ℕ) (hc : 0 ≤ c) : Background m n where
  Index := EnvIndex m n
  first i := i.1.1
  last i := i.1.2
  offset i := wind false (word i.2)
  wt := remWt c
  law := rem_weight hc m n

def combined (a c : ℝ) (σ τ : State m n) (z : Term n × Term n) :=
  stepEntry c τ σ z.1 * stepEntry a σ τ z.2

theorem combined_weight (ha : 0 ≤ a) (hc : 0 ≤ c) (σ τ : State m n) :
    Weight (combined a c σ τ) :=
  (step_weight hc τ σ).pair (step_weight ha σ τ)

theorem observe_pairs (ha : 0 ≤ a) (hc : 0 ≤ c) (F : Test (exterior m n hc)) :
    observe a (exterior m n hc) F =
      ∑ σ, ∑ τ, ∑' z : Term n × Term n,
        combined a c σ τ z * bit (F ((σ,τ),z.1) (word z.2)) := by
  let g (i : EnvIndex m n) := remWt c i * ∑' t, stepEntry a i.1.1 i.1.2 t *
    bit (F i (word t))
  have hg (i : EnvIndex m n) : 0 ≤ g i := mul_nonneg ((rem_weight hc m n).nn i)
    (tsum_nonneg fun t => mul_nonneg ((step_weight ha ..).nn t) (bit_nn _))
  have hs : Summable g := by
    refine (summable_prod_of_nonneg hg).mpr ⟨fun x => ?_,(hasSum_fintype _).summable⟩
    have hh := ((combined_weight ha hc x.1 x.2).mask
      (fun z => F (x,z.1) (word z.2))).sum.prod
    simp only [combined,mul_assoc,tsum_mul_left] at hh
    exact hh
  change (∑' i, g i) = _
  rw [hs.tsum_prod,tsum_fintype,Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  have hh := ((combined_weight ha hc σ τ).mask (fun z => F ((σ,τ),z.1) (word z.2))).sum
  rw [hh.tsum_prod]
  simp only [g,remWt,combined,mul_assoc,tsum_mul_left]

end QXY.Ray
