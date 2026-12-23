module

public import QXY.CalendarMean
public import QXY.CalendarLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing the four colors turns the rate three clocks into the physical rate twelve. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {m n d : ℕ} {x : Site n} {σ τ : State m n}

variable {l : ℕ} {t : Times d l}

variable (σ τ) (F : List (Arc n) → ℝ)

def realGate (u : List (Arc n)) := normalized σ τ u * F u

def sampleValue (s : Frame n d) := measured σ τ s * (F (book s))

theorem sample_nn (hf : ∀ u, 0 ≤ F u) (s : Frame n d) : 0 ≤ sampleValue σ τ F s :=
  mul_nonneg (measured_nn ..) (hf _)

theorem sample_bound (hf' : ∀ u, F u ≤ 1) (s : Frame n d) :
    sampleValue σ τ F s ≤ volumeLimit^Fintype.card (Site n) :=
  (mul_le_of_le_one_right (measured_nn ..) (hf' _)).trans (measured_bound ..)

theorem sample_sum (hm : Polar.Tall m) (hd : l ≤ d) (ht : Function.Injective t) :
    ∑ u : Fin l → TypeArc n, sampleValue σ τ F (record u t) =
      4^l * ∑ u : Fin l → Arc n, realGate σ τ F (List.ofFn u) := by
  let e : ((Fin l → Arc n) × (Fin l → Tint)) ≃ (Fin l → TypeArc n) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm
  rw [← e.sum_comp (fun u => sampleValue σ τ F (record u t)),Fintype.sum_prod_type,
    ← ordered_sum (realGate σ τ F) t hd ht,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  change ∑ χ, measured σ τ (record (coated u χ) t) * (F (book (record (coated u χ) t))) = _
  simp only [color_book u _ hd ht,← sum_mul,grid_mean hm _ _ u hd ht,realGate,mul_assoc]

def result (d : ℕ) := ∑' s : Frame n d, law 3 s * sampleValue σ τ F s

open Filter Topology

theorem result_limit (hf : ∀ u, 0 ≤ F u) (hf' : ∀ u, F u ≤ 1) (hm : Polar.Tall m) :
    Tendsto (result σ τ F) atTop
      (𝓝 (∑' v : Term n, stepEntry (span m) σ τ v * (F (word v)))) := by
  have h := (step_weight (span_pos m).le σ τ).test (fun t => hf (word t)) (fun t => hf' (word t))
  have he := (term_series h.nn).mp h.sum.hasSum
  let v := fun l => (4:ℝ)^l * ∑ u : Fin l → Arc n, realGate σ τ F (List.ofFn u)
  have hg : HasSum (fun l => poisson 3 l * v l) (∑' t, stepEntry (span m) σ τ t *
      (F (word t))) := by
    refine he.congr_fun fun k => ?_
    unfold v
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [realGate,Ray.normalized,word,List.length_ofFn,stepEntry,poisson,span,
      div_eq_mul_inv,show (12:ℝ) = 3*4 by norm_num,mul_pow]
    ring
  rw [← hg.tsum_eq]
  exact calendar_limit (by norm_num : (0:ℝ) ≤ 3) _ v
    (fun _ => sample_nn σ τ F hf) (fun _ => sample_bound σ τ F hf')
    (fun l d hd _ ht => sample_sum σ τ F hm hd ht)

end QXY.Mark
