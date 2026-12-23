module

public import QXY.FourMore
public import QXY.TwistedLetters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common dominator for the phase and its first two derivatives at fixed ceiling. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Ray

variable {m n ν : ℕ} {s β : ℝ}

def phase0 (i : Bool) (θ : ℝ) (p : Page n) := Real.cos (θ*turns i p)
def phase1 (i : Bool) (θ : ℝ) (p : Page n) := -Real.sin (θ*turns i p)*turns i p
def phase2 (i : Bool) (θ : ℝ) (p : Page n) := -Real.cos (θ*turns i p)*turns i p*turns i p

theorem phase0_rule (i : Bool) (θ : ℝ) (p : Page n) :
    HasDerivAt (fun z => phase0 i z p) (phase1 i θ p) θ := by
  simpa only [phase0,phase1,one_mul] using ((hasDerivAt_id' θ).mul_const (turns i p)).cos

theorem phase1_rule (i : Bool) (θ : ℝ) (p : Page n) :
    HasDerivAt (fun z => phase1 i z p) (phase2 i θ p) θ := by
  simpa only [phase1,phase2,one_mul,Pi.neg_apply,neg_mul] using
    ((((hasDerivAt_id' θ).mul_const (turns i p)).sin.neg).mul_const (turns i p))

def Minor (f : Page n → ℝ) := ∀ p, |f p| ≤ cover p

theorem phase0_cost (i : Bool) (θ : ℝ) : Minor (n:=n) (phase0 i θ) :=
  fun p => (Real.abs_cos_le_one _).trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))

theorem phase1_cost (i : Bool) (θ : ℝ) : Minor (n:=n) (phase1 i θ) := by
  intro p
  rw [phase1,abs_mul,abs_neg]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    ((wind_pow i _).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))

theorem phase2_cost (i : Bool) (θ : ℝ) : Minor (n:=n) (phase2 i θ) := by
  intro p
  rw [phase2,abs_mul,abs_mul,abs_neg,mul_assoc,← sq,sq_abs]
  exact (mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)).trans (wind_sq i _)

theorem Minor.dom {f : Page n → ℝ} (h : Minor f) (p : Page n) {r : ℝ} (hr : 0 ≤ r) :
    ‖r*f p‖ ≤ r*cover p := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (h p) hr

theorem Minor.summable {f : Page n → ℝ} (h : Minor f) (hs : Height m ν s) (hb : 0 ≤ β) :
    Summable (fun p => spiral m n ν s β p * f p) :=
  (major_sum hs hb n).summable.of_norm_bounded (fun p => h.dom p (spiral_nn hs hb _))

theorem seam_sum (hs : Height m ν s) (hb : 0 ≤ β) (n : ℕ) (i : Bool) (θ : ℝ) :
    HasSum (fun p => spiral m n ν s β p * phase0 i θ p) (angle m n ν β i θ) := by
  have hh := (phase0_cost (n:=n) i θ).summable hs hb
  rw [hh.hasSum_iff,hh.tsum_sigma]
  simp only [tsum_fintype]
  exact (angle_levels m n ν s β i θ).tsum_eq

theorem seam_first (hs : Height m ν s) (hb : 0 ≤ β) (n : ℕ) (i : Bool) (θ : ℝ) :
    HasDerivAt (angle m n ν β i) (∑' p, spiral m n ν s β p * phase1 i θ p) θ := by
  have he : angle m n ν β i = fun z => ∑' p, spiral m n ν s β p * phase0 i z p :=
    funext fun z => (seam_sum hs hb n i z).tsum_eq.symm
  rw [he]
  exact hasDerivAt_tsum (major_sum hs hb n).summable
    (fun p z => (phase0_rule i z p).const_mul _)
    (fun p z => (phase1_cost i z).dom p (spiral_nn hs hb _)) (seam_sum hs hb n i 0).summable θ

theorem seam_second (hs : Height m ν s) (hb : 0 ≤ β) (n : ℕ) (i : Bool) (θ : ℝ) :
    HasDerivAt (deriv (angle m n ν β i)) (∑' p, spiral m n ν s β p * phase2 i θ p) θ := by
  have he : deriv (angle m n ν β i) = fun z => ∑' p, spiral m n ν s β p * phase1 i z p :=
    funext fun z => (seam_first hs hb n i z).deriv
  rw [he]
  exact hasDerivAt_tsum (major_sum hs hb n).summable
    (fun p z => (phase1_rule i z p).const_mul _)
    (fun p z => (phase2_cost i z).dom p (spiral_nn hs hb _))
    ((phase1_cost i 0).summable hs hb) θ

end QXY.Bose
