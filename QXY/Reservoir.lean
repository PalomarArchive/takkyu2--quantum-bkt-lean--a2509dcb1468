module

public import QXY.ThermalBoost
public import QXY.BoseMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The remaining imaginary time is a positive exterior measure, including its winding. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Matrix NormedSpace

variable {m n ν : ℕ} {β a c : ℝ}

def sheet (ν : ℕ) (a : ℝ) (σ τ : State m n) := ticket ν (room m ν) a (standard n) σ τ

theorem sheet_sum (ha : 0 ≤ a) (ν : ℕ) (σ τ : State m n) :
    HasSum (sheet ν a σ τ) (exp (a • baseBox m n ν) σ τ) := by
  simpa only [sheet,baseBox,unit_factors,mul_one] using
    ticket_sum (high_self m ν) ha (standard_slots n)
      (show ∀ e, 0 ≤ pureRate n e from fun _ => zero_le_one) σ τ

theorem sheet_weight (ha : 0 ≤ a) (ν : ℕ) (σ τ : State m n) : Weight (sheet ν a σ τ) :=
  ⟨ticket_nn (high_self m ν) ha (standard_slots n) σ τ,(sheet_sum ha ν σ τ).summable⟩

abbrev Ends (m n : ℕ) := (State m n × State m n) × Page n

def remainderWt (ν : ℕ) (c : ℝ) (k : Ends m n) := sheet ν c k.1.2 k.1.1 k.2

theorem ends_law (hc : 0 ≤ c) (m n ν : ℕ) : Weight (remainderWt (m:=m) (n:=n) ν c) := by
  have h (k : Ends m n) : 0 ≤ remainderWt ν c k := (sheet_weight hc ν k.1.2 k.1.1).nn k.2
  exact ⟨h,(summable_prod_of_nonneg h).mpr ⟨fun x => (sheet_weight hc ν x.2 x.1).sum,
    (hasSum_fintype _).summable⟩⟩

def reservoir (m n ν : ℕ) (hc : 0 ≤ c) (i : Bool) : Background m n where
  Index := Ends m n
  first k := k.1.1
  last k := k.1.2
  offset k := turns i k.2
  wt := remainderWt ν c
  law := ends_law hc m n ν

theorem close_trace (hc : 0 ≤ c) (ν : ℕ) (A : Op m n) :
    (∑' k : Ends m n, remainderWt ν c k * A k.1.1 k.1.2) = (A * exp (c • baseBox m n ν)).trace := by
  have hs : Summable fun k : Ends m n => remainderWt ν c k * A k.1.1 k.1.2 := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun x => ((sheet_weight hc ν x.2 x.1).sum.mul_right (A x.1 x.2)).norm,
        (hasSum_fintype _).summable⟩
  rw [hs.tsum_prod,tsum_fintype,Fintype.sum_prod_type,trace]
  refine sum_congr rfl fun σ _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun τ _ => ?_
  exact ((sheet_sum hc ν τ σ).mul_right (A σ τ)).tsum_eq.trans (mul_comm ..)

theorem close_free (hc : 0 ≤ c) (m n ν : ℕ) (a : ℝ) (i : Bool) (q : Shot n) :
    outcome ν a (standard n) (pureRate n) q (reservoir m n ν hc i) =
      (exp (bath m n ν (c+a)) * endOp m ν q).trace := by
  unfold outcome
  rw [show bath m n ν (c+a) = (c+a) • baseBox m n ν from (field_standard ..).symm,add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _),
    Matrix.mul_assoc,trace_mul_comm]
  exact close_trace hc ν _

theorem close_part (hc : 0 ≤ c) (m n ν : ℕ) (a : ℝ) (i : Bool) :
    outcome ν a (standard n) (pureRate n) none (reservoir m n ν hc i) =
      partition m n ν (c+a) := by
  rw [close_free,endOp,mul_one]; rfl

theorem close_pair (hc : 0 ≤ c) (m ν : ℕ) (a : ℝ) (i : Bool) (x : Site n) :
    outcome ν a (standard n) (pureRate n) (some (0,x)) (reservoir m n ν hc i) +
    outcome ν a (standard n) (pureRate n) (some (x,0)) (reservoir m n ν hc i) =
      2 * ((ν:ℝ)⁻¹ * numerator m ν (c+a) x) := by
  have he : (exp (bath m n ν (c+a)) * move m x 0).trace =
      (exp (bath m n ν (c+a)) * move m 0 x).trace := by
    rw [← trace_transpose,transpose_mul,← Matrix.exp_transpose,(bath_symm ..).eq,move_t,
      trace_mul_comm]
  simp only [close_free,endOp,Matrix.mul_smul,trace_smul,smul_eq_mul,he,← two_mul]
  rfl

end QXY.Bose
