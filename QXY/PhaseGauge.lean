module

public import QXY.CoverBounds
import Mathlib.Tactic.Ring

/-! Moving a seam by a diagonal gauge on the full quantum spin space. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace
open scoped ComplexConjugate Matrix.Norms.Operator

namespace QXY

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]

def cis (t : ℝ) := Complex.exp (t * Complex.I)
def spinPhase (b : Bool) (t : ℝ) := cis (if b then -t else t)
def tag (φ : E → ℝ) : Tags E := fun p => spinPhase p.2 (φ p.1)

theorem cis_add (t u : ℝ) : cis (t+u) = cis t * cis u := by
  rw [cis,cis,cis,Complex.ofReal_add,add_mul,Complex.exp_add]

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]
@[simp] theorem cis_norm (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem cis_conj (t : ℝ) : conj (cis t) = cis (-t) := by
  simp [cis,← Complex.exp_conj]

theorem spinPhase_add (b : Bool) (t u : ℝ) :
    spinPhase b (t+u) = spinPhase b t * spinPhase b u := by
  cases b <;> simp [spinPhase,cis_add,mul_comm]

theorem spinPhase_not (b : Bool) (t : ℝ) : spinPhase (!b) t = spinPhase b (-t) := by
  cases b <;> simp [spinPhase]

@[simp] theorem spinPhase_zero (b : Bool) : spinPhase b 0 = 1 := by
  cases b <;> simp [spinPhase]

theorem spinPhase_quarter (b : Bool) : spinPhase b (Real.pi/2) = chirality b := by
  have h : cis (Real.pi/2) = Complex.I := by
    simp [cis]
  cases b
  · exact h
  · simpa [spinPhase,chirality] using congrArg (conj : ℂ → ℂ) h

omit [Fintype E] in
theorem tag_paired (φ : E → ℝ) : Paired (tag φ) := by
  intro e b; cases b <;> simp [tag,spinPhase]

omit [Fintype E] in
theorem tag_norm (φ : E → ℝ) (a : E × Bool) : ‖tag φ a‖ ≤ 1 := by simp [tag,spinPhase]

omit [Fintype E] in
theorem tag_zero : tag (fun _ : E => 0) = neutral E := by funext p; simp [tag,neutral]

def phaseCharge (f : X → ℝ) {m : ℕ} (σ : Spins m X) : ℝ :=
  ∑ x, (σ x).val * f x

def gaugeMatrix (m : ℕ) (f : X → ℝ) : SpinMat m X := diagonal (fun σ => cis (phaseCharge f σ))

theorem gauge_cancel (m : ℕ) (f : X → ℝ) : gaugeMatrix m f * gaugeMatrix m (-f) = 1 := by
  rw [gaugeMatrix,gaugeMatrix,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext σ
  rw [← cis_add]
  simp [phaseCharge]

theorem phaseCharge_site (m : ℕ) (f : X → ℝ) (x : X) (b : Bool)
    {σ τ : Spins m X} (h : siteSpin m x b σ τ ≠ 0) :
    phaseCharge f σ = (if b then -f x else f x) + phaseCharge f τ := by
  rw [siteSpin,slot_apply] at h
  split at h
  · next h' =>
    rw [← sub_eq_iff_eq_add,phaseCharge,phaseCharge, ← sum_sub_distrib,sum_eq_single_of_mem x (mem_univ _)]
    · cases b
      · have e := ladderC_ne (i := σ x) (j := τ x) h
        rw [e]; push_cast; ring
      · have e := ladderC_ne (i := τ x) (j := σ x) h
        rw [e]; push_cast; simp; ring
    exact fun y _ hy => by rw [h' y hy,sub_self]
  exact False.elim (h rfl)

theorem gauge_site (m : ℕ) (f : X → ℝ) (x : X) (b : Bool) :
    gaugeMatrix m f * siteSpin m x b =
      spinPhase b (f x) • siteSpin m x b * gaugeMatrix m f := by
  ext σ τ
  rw [gaugeMatrix,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases h : siteSpin m x b σ τ = 0
  · simp [h]
  rw [phaseCharge_site m f x b h,cis_add,spinPhase]
  ring

omit [Fintype E] in
theorem gauge_edge (m : ℕ) (f : X → ℝ) (g : Net E X) (e : E) (b : Bool) :
    gaugeMatrix m f * edgeOp m g (e,b) =
      spinPhase b (f (g e true) - f (g e false)) • edgeOp m g (e,b) * gaugeMatrix m f := by
  rw [edgeOp,← mul_assoc,gauge_site,mul_assoc,gauge_site,← mul_assoc,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,spinPhase_not,← spinPhase_add,sub_eq_add_neg]

theorem exp_pass {A B M : Mat X ℂ} (h : M*A = B*M) : M * exp A = exp B * M := by
  have hp (n : ℕ) : M * A^n = B^n * M := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ,← mul_assoc,ih,mul_assoc,h,mul_assoc]
  refine ((exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_left M).unique ?_
  refine ((exp_series_hasSum_exp' (𝕂 := ℂ) B).mul_right M).congr_fun (fun n => ?_)
  rw [Matrix.mul_smul,hp,Matrix.smul_mul]

theorem netZ_gauge (m : ℕ) (c : ℝ) (g : Net E X) (f : X → ℝ) {φ ψ : E → ℝ}
    (h : ∀ e, φ e + (f (g e true) - f (g e false)) = ψ e) :
    netZ m c g (tag φ) = netZ m c g (tag ψ) := by
  let A := network m c g (tag φ)
  let B := network m c g (tag ψ)
  have he : gaugeMatrix m f * A = B * gaugeMatrix m f := by
    simp only [A,B,network,install, Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun ⟨e,b⟩ _ => ?_
    rw [gauge_edge,Matrix.smul_mul,smul_smul,tag,tag,← spinPhase_add,h]
  change (exp A).trace.re = (exp B).trace.re
  have hr : gaugeMatrix m (-f) * gaugeMatrix m f = 1 := by simpa using gauge_cancel m (-f)
  rw [← one_mul (exp A),← hr,mul_assoc, exp_pass he,← mul_assoc,trace_mul_cycle,
    gauge_cancel,one_mul]

end QXY
