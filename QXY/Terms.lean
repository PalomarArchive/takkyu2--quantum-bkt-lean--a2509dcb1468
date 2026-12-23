module

public import QXY.Layer
public import QXY.High
public import QXY.Ginibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The countable positive expansion of a heat kernel entry for arbitrary bond rates. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix NormedSpace

abbrev Term (n : ℕ) := (l : ℕ) × (Fin l → Arc n)

variable {m n l d : ℕ} {c : ℝ}

def word (t : Term n) := List.ofFn t.2

def entry (w : Arc n → ℝ) (σ τ : State m n) (t : Term n) :=
  (t.1.factorial:ℝ)⁻¹ * (factor w (word t) * chain m (word t) σ τ)

def stepEntry (c : ℝ) (σ τ : State m n) (t : Term n) :=
  poisson c t.1 * chain m (word t) σ τ

theorem const_entry (c : ℝ) (σ τ : State m n) : entry (fun _ => c) σ τ = stepEntry c σ τ := by
  funext t
  simp only [entry,stepEntry,factor_const,word,List.length_ofFn,poisson,div_eq_mul_inv]
  ring

theorem entry_nn {w : Arc n → ℝ} (hw : ∀ a, 0 ≤ w a) (σ τ : State m n) (t : Term n) :
    0 ≤ entry w σ τ t :=
  mul_nonneg (by positivity) (mul_nonneg (factor_nn hw _) (chain_nn ..))

theorem term_series {f : Term n → ℝ} (hf : ∀ t, 0 ≤ f t) :
    HasSum f c ↔ HasSum (fun l => ∑ u : Fin l → Arc n, f ⟨l,u⟩) c := by
  constructor
  · intro h
    exact h.sigma fun _ => hasSum_fintype _
  intro h
  have hs : Summable f := by
    apply (summable_sigma_of_nonneg hf).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simp only [tsum_fintype]; exact h.summable
  rw [hs.hasSum_iff,hs.tsum_sigma]
  simp only [tsum_fintype]
  exact h.tsum_eq

theorem entry_sum {w : Arc n → ℝ} (hw : ∀ a, 0 ≤ w a) (σ τ : State m n) :
    HasSum (entry w σ τ) (exp (gen m n w) σ τ) := by
  rw [term_series (entry_nn hw σ τ)]
  refine (exp_entry_sum (gen m n w) σ τ).congr_fun fun l => ?_
  rw [gen,ordered_pow,Matrix.sum_apply,mul_sum]
  simp only [factor_chain,Matrix.smul_apply,smul_eq_mul,entry,word]

theorem step_sum (hc : 0 ≤ c) (σ τ : State m n) :
    HasSum (stepEntry c σ τ) (evol m n c σ τ) := by
  rw [← const_entry]
  exact entry_sum (fun _ => hc) _ _

theorem step_weight (hc : 0 ≤ c) (σ τ : State m n) : Weight (stepEntry c σ τ) := by
  rw [← const_entry]
  exact ⟨entry_nn (fun _ => hc) σ τ,(entry_sum (fun _ => hc) σ τ).summable⟩

theorem chain_size (m : ℕ) (u : List (Arc n)) :
    Bound (chain m u) ((cap m ^ 2)^u.length) := by
  induction u with
  | nil => rw [chain_nil,List.length_nil,pow_zero]; exact one_bound _
  | cons a u ih =>
    rw [chain_cons,List.length_cons,pow_succ' (cap m ^ 2) u.length]
    exact (pair_bound m (dst a) (src a)).mul ih (sq_nonneg _) (by positivity)

def normalized (σ τ : State m n) (u : List (Arc n)) :=
  chain m u σ τ / (cap m ^ 2)^u.length

theorem normalized_nn (σ τ : State m n) (u : List (Arc n)) : 0 ≤ normalized σ τ u :=
  div_nonneg (chain_nn ..) (by positivity)

theorem normalized_le (σ τ : State m n) (u : List (Arc n)) : normalized σ τ u ≤ 1 := by
  have hp := cap_pos m
  rw [normalized,div_le_iff₀ (by positivity),one_mul]
  exact (single_le_sum (fun t _ => chain_nn m u σ t) (mem_univ τ)).trans
    ((chain_size m u).2.1 σ)

theorem read_normalized (σ τ : State m n) (s : Script n d) :
    normalized σ τ (reading s) = physical σ τ s := by
  have hp := cap_pos m
  rw [normalized,chain_entry,mul_div_cancel_left₀ _ (by positivity)]

end QXY.Ray
