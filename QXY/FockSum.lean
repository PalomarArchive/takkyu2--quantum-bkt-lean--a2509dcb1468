module

public import QXY.FockBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute convergence and exchange of the ceiling limit with the number-sector sum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Filter Topology

variable {n m k : ℕ} {v : ℝ}

def level (f : State m n → ℝ) (k : ℕ) := ∑ σ with count σ = k, f σ

theorem level_total (f : State m n → ℝ) : HasSum (level f) (∑ σ, f σ) := by
  refine (hasSum_sum (s:=univ) fun σ _ => hasSum_ite_eq' (count σ) (f σ)).congr_fun fun k => ?_
  rw [level,sum_filter]

theorem level_nn {f : State m n → ℝ} (hf : ∀ σ, 0 ≤ f σ) (k : ℕ) :
    0 ≤ level f k := sum_nonneg fun _ _ => hf _

theorem level_le {f : State m n → ℝ} {g : State k n → ℝ} (h : m ≤ k)
    (hf : ∀ σ, f σ ≤ g (extend h σ)) (hg : ∀ τ, 0 ≤ g τ) (l : ℕ) :
    level f l ≤ level g l := by
  unfold level
  refine (sum_le_sum fun σ _ => hf σ).trans ?_
  rw [← sum_image (extend_inj h).injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hg _)
  rintro τ hτ
  obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hτ
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hσ).2⟩

def Stabilizes (f : ∀ m, State m n → ℝ) (b : ℕ → ℝ) :=
  ∀ {k m : ℕ}, k ≤ m → level (f m) k = b k

variable {f : ∀ m, State m n → ℝ} {b : ℕ → ℝ}

theorem Stabilizes.limit (h : Stabilizes f b) (k : ℕ) :
    Tendsto (fun m => level (f m) k) atTop (𝓝 (b k)) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun _ e => (h e).symm)

theorem dominated_sector (h : Stabilizes f b) (ht : Tendsto (fun m => ∑ σ, f m σ) atTop (𝓝 v))
    {g : ℕ → ℝ} (hg : Summable g) (hd : ∀ m k, ‖level (f m) k‖ ≤ g k) :
    HasSum b v := by
  have hs : Summable b := .of_norm_bounded hg (fun k => (h (le_refl k)) ▸ hd k k)
  have hh := tendsto_tsum_of_dominated_convergence hg h.limit (Eventually.of_forall hd)
  simp only [(level_total _).tsum_eq] at hh
  exact hs.hasSum_iff.mpr (tendsto_nhds_unique hh ht)

structure Growing (f : ∀ m, State m n → ℝ) : Prop where
  nn : ∀ m σ, 0 ≤ f m σ
  up : ∀ {m k} (h : m ≤ k) σ, f m σ ≤ f k (extend h σ)

theorem Growing.dominate (hf : Growing f) (h : Stabilizes f b) (m k : ℕ) :
    level (f m) k ≤ b k := by
  rw [← h (le_max_right m k)]
  exact level_le (le_max_left _ _) (hf.up _) (hf.nn _) _

theorem Growing.sectors (hf : Growing f) (h : Stabilizes f b)
    (ht : Tendsto (fun m => ∑ σ, f m σ) atTop (𝓝 v)) : HasSum b v := by
  have hb : 0 ≤ b := fun k => (level_nn (hf.nn k) k).trans_eq (h (le_refl k))
  have hs : Summable b := by
    refine summable_of_sum_le (c:=v) hb fun S => ?_
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum S (fun k _ => h.limit k)) ht ?_
    exact Eventually.of_forall fun m => ((level_total (f m)).summable.sum_le_tsum S
      (fun k _ => level_nn (hf.nn m) k)).trans_eq (level_total (f m)).tsum_eq
  exact dominated_sector h ht hs fun m k => by
    rw [Real.norm_eq_abs,abs_of_nonneg (level_nn (hf.nn m) k)]
    exact hf.dominate h m k

end QXY.Bose
