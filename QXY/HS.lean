module

public import QXY.NearRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Squared Hilbert-Schmidt norms and two-insertion trace estimates. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {D : Type} [Fintype D] {A B : Matrix D D ℂ} {a b : ℝ}

def hs (A : Matrix D D ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖^2

theorem hs_nn (A : Matrix D D ℂ) : 0 ≤ hs A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem hs_star (A : Matrix D D ℂ) : hs Aᴴ = hs A := by
  simp only [hs,conjTranspose_apply,norm_star]
  rw [sum_comm]

theorem hs_trace (A : Matrix D D ℂ) : hs A = (A * Aᴴ).trace.re := by
  simp only [hs,trace,Complex.re_sum,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

theorem trace_cs (A B : Matrix D D ℂ) : ‖(A*B).trace‖^2 ≤ hs A * hs B := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun p : D×D => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,
    sum_comm (f := fun i j => ‖B j i‖^2)] at h
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [diag_apply,Matrix.mul_apply]
  simpa only [norm_mul] using norm_sum_le univ (fun j => A i j * B j i)

def HBound (A : Matrix D D ℂ) (a : ℝ) : Prop := ∀ B, hs (A * B) ≤ a^2 * hs B

theorem HBound.mul (ha : HBound A a) (hb : HBound B b) :
    HBound (A*B) (a*b) := by
  intro X
  rw [Matrix.mul_assoc,mul_pow,mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _))

theorem HBound.mono (ha : HBound A a) (hp : 0 ≤ a) (hab : a ≤ b) : HBound A b :=
  fun X => (ha X).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hab _) (hs_nn _))

theorem hs_right (ha : HBound Aᴴ a) (B : Matrix D D ℂ) : hs (B*A) ≤ a^2 * hs B := by
  rw [← hs_star (B*A),conjTranspose_mul,← hs_star B]
  exact ha Bᴴ

variable [DecidableEq D]

theorem HBound.pow (ha : HBound A a) (n : ℕ) : HBound (A^n) (a^n) := by
  induction n with
  | zero => intro B; simp
  | succ n ih => rw [pow_succ,pow_succ a]; exact ih.mul ha

theorem hs_unitary (u : unitaryGroup D ℂ) (A : Matrix D D ℂ) : hs (u.val*A) = hs A := by
  rw [hs_trace,hs_trace,conjTranspose_mul,← Matrix.mul_assoc,
    ← Matrix.star_eq_conjTranspose u.val,trace_mul_cycle,← Matrix.mul_assoc (star _),u.property.1,one_mul]

theorem hs_unitary_star (u : unitaryGroup D ℂ) (A : Matrix D D ℂ) :
    hs (star u.val * A) = hs A := hs_unitary (star u) A

theorem hbound_diag {f : D → ℝ} (h : ∀ i, |f i| ≤ a) :
    HBound (diagonal (fun i => (f i:ℂ))) a := by
  intro X
  rw [hs,hs,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [diagonal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h _) _) (sq_nonneg _)

theorem hbound_trace {N : ℕ} (h : A.IsHermitian) (hn : Even N) (hp : N ≠ 0)
    (hb : 0 < b) (hs' : (A^N).trace.re ≤ b^N) : HBound A b := by
  have he (i : D) : |h.eigenvalues i| ≤ b := by
    have hx := power_max hn hp (powers_unit h hb hs') i
    rwa [abs_div,abs_of_pos hb,div_le_one hb] at hx
  intro X
  conv_lhs =>
    rw [h.spectral_theorem,Unitary.conjStarAlgAut_apply,Matrix.mul_assoc,Matrix.mul_assoc,
      hs_unitary]
  exact (hbound_diag he _).trans_eq (congrArg (b^2 * ·) (hs_unitary_star _ _))

end QXY
