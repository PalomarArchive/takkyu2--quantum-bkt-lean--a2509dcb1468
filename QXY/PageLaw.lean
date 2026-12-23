module

public import QXY.Alphabet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive ordered words for any ceiling at or above the potential, including a terminal insertion. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Ray

variable {m n ν : ℕ} {s c : ℝ} {u : Site n → ℝ} {w : Arc n → ℝ} {B : Op m n}

def prefactor (n : ℕ) (s c : ℝ) (l : ℕ) := Real.exp (-(c*shift n s))*poisson c l

theorem prefactor_nn (hc : 0 ≤ c) (n : ℕ) (s : ℝ) (l : ℕ) : 0 ≤ prefactor n s c l := by
  unfold prefactor poisson; positivity

def ticket (ν : ℕ) (s c : ℝ) (u : Site n → ℝ) (σ τ : State m n) (p : Page n) :=
  prefactor n s c p.1 * run m ν s u (script p) σ τ

def contribution (ν : ℕ) (s c : ℝ) (u : Site n → ℝ) (B : Op m n) (p : Page n) :=
  prefactor n s c p.1 * (run m ν s u (script p) * B).trace

theorem ticket_nn (hs : Height m ν s) (hc : 0 ≤ c) (hu : Slots u)
    (σ τ : State m n) (p : Page n) : 0 ≤ ticket ν s c u σ τ p :=
  mul_nonneg (prefactor_nn hc ..) (run_nn hs hu _ _ _)

theorem contribution_nn (hs : Height m ν s) (hc : 0 ≤ c) (hu : Slots u)
    (hB : PositiveEntries B) (p : Page n) : 0 ≤ contribution ν s c u B p :=
  mul_nonneg (prefactor_nn hc ..) ((run_nn hs hu _).mul hB).trace

theorem page_series {f : Page n → ℝ} (hf : ∀ t, 0 ≤ f t) :
    HasSum f c ↔ HasSum (fun l => ∑ v : Fin l → Glyph n, f ⟨l,v⟩) c := by
  constructor
  · intro h
    exact h.sigma fun _ => hasSum_fintype _
  intro h
  have ht : Summable f := by
    apply (summable_sigma_of_nonneg hf).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simp only [tsum_fintype]; exact h.summable
  rw [ht.hasSum_iff,ht.tsum_sigma]
  simp only [tsum_fintype]
  exact h.tsum_eq

def counted (m ν : ℕ) (s : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) :=
  ∑ a : Glyph n, liftRate w a • letter m ν s u a

theorem field_exp (m ν : ℕ) (s c : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) :
    exp (c • field m ν u w) =
      Real.exp (-(c*shift n s)) • exp (c • counted m ν s u w) := by
  rw [counted,letters_sum,smul_add,smul_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_scalar_r,Matrix.mul_smul,mul_one,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    one_smul]

theorem ticket_sum (hs : Height m ν s) (hc : 0 ≤ c) (hu : Slots u)
    (hw : ∀ e, 0 ≤ w e) (σ τ : State m n) :
    HasSum (fun p => ticket ν s c u σ τ p * factor w (hops p))
      (exp (c • field m ν u w) σ τ) := by
  rw [page_series (fun p => mul_nonneg (ticket_nn hs hc hu σ τ p) (factor_nn hw _)),
    field_exp m ν s,Matrix.smul_apply,smul_eq_mul]
  refine ((exp_entry_sum _ σ τ).mul_left _).congr_fun fun l => ?_
  rw [smul_pow,counted,ordered_pow,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  simp only [Finset.mul_sum,run_rate,Matrix.smul_apply,smul_eq_mul,ticket,prefactor,
    poisson,script,hops]
  refine sum_congr rfl fun v _ => ?_
  ring

theorem contribution_sum (hs : Height m ν s) (hc : 0 ≤ c) (hu : Slots u)
    (hw : ∀ e, 0 ≤ w e) (hB : PositiveEntries B) :
    HasSum (fun p => contribution ν s c u B p * factor w (hops p))
      (exp (c • field m ν u w) * B).trace := by
  rw [page_series (fun p => mul_nonneg (contribution_nn hs hc hu hB p) (factor_nn hw _)),
    field_exp m ν s,Matrix.smul_mul,trace_smul,smul_eq_mul]
  refine ((trace_exp_sum _ B).mul_left _).congr_fun fun l => ?_
  rw [smul_pow,counted,ordered_pow,Matrix.smul_mul,trace_smul,smul_eq_mul,
    Finset.sum_mul,trace_sum]
  simp only [Finset.mul_sum,run_rate,Matrix.smul_mul,trace_smul,smul_eq_mul,
    contribution,prefactor,poisson,script,hops]
  refine sum_congr rfl fun v _ => ?_
  ring

end QXY.Bose
