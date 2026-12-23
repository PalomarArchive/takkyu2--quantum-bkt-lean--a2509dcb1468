module

public import QXY.Columns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The transfer matrix on finite lists of cut events and its Fourier variable. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology NormedSpace
open scoped Matrix.Norms.Operator

namespace QXY

variable {m n p k : ℕ} {c : ℝ}

def signStep (b : Bool) : ℤ := if b then -1 else 1
def signal : Mark p → ℤ
  | none => 0
  | some a => signStep a.2
def flow (s : Record p k) : ℤ := ∑ i, signal (s i)

def rootWeight (k : ℕ) (c : ℝ) : Mark p → ℝ
  | none => 1
  | some _ => Real.sqrt (dt k * c)

def recordWeight (c : ℝ) (s : Record p k) : ℝ := ∏ i, rootWeight k c (s i)

def tickMap (m p k : ℕ) (c v : ℝ) (a b : Mark p) :=
  gated (leftOp m) (rightOp m) (interior m p c v) (dt k) a b

def columnMat (k : ℕ) (c v : ℝ) (B : Mat (Column m p) ℂ) : Mat (Record p k) ℂ :=
  Matrix.of fun s t =>
    (recordWeight c s : ℂ) * recordWeight c t * cutTransfer k (tickMap m p k c v) B s t

def TM (m p k : ℕ) (c v : ℝ) : Mat (Record p k) ℂ :=
  columnMat k c v (1 : Mat (Column m p) ℂ)

def seamColumn (u : ℝ) (x : Coord n) (M : Mat (Record p k) ℂ) : Mat (Record p k) ℂ :=
  Matrix.of fun s t => phase (vAngles u x) (flow t) * M s t

def rightWeight (k : ℕ) (c u : ℝ) (x : Coord n) (a : Mark p) :=
  (rootWeight k c a : ℂ) * phase (vAngles u x) (signal a)

theorem phase_signal (b : Bool) (t : ℝ) : phase t (signStep b) = spinPhase b t := by
  cases b <;> simp [phase,spinPhase,signStep,cis]

theorem weight_product (hc : 0 ≤ c) (k : ℕ) (u : ℝ) (x : Coord n) (a : Mark p) :
    (rootWeight k c a : ℂ) * rightWeight k c u x a = tickWeight (xWeight c u) x a (dt k) := by
  cases a with
  | none => simp [rootWeight,rightWeight,signal,phase,tickWeight]
  | some i =>
    have hd : 0 ≤ dt k := by unfold dt; positivity
    rw [rightWeight,← mul_assoc, ← Complex.ofReal_mul,rootWeight, ← sq,Real.sq_sqrt (mul_nonneg hd hc),
      signal,phase_signal,tickWeight,xWeight, Complex.real_smul,Complex.ofReal_mul,mul_assoc]
    rfl

theorem phase_sum {I : Type} (t : ℝ) (f : I → ℤ) (s : Finset I) :
    ∏ i ∈ s, phase t (f i) = phase t (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,phase_add]

theorem right_product (c u : ℝ) (x : Coord n) (s : Record p k) :
    ∏ i, rightWeight k c u x (s i) = (recordWeight c s : ℂ) * phase (vAngles u x) (flow s) := by
  simp only [rightWeight,prod_mul_distrib,recordWeight,Complex.ofReal_prod,flow,phase_sum]

def clockStep (m : ℕ) (c : ℝ) (n p : ℕ) (u v : ℝ) (k : ℕ) :=
  gateStep (n := n) (I := Lane p) (xWeight c u) (leftOp m) (rightOp m) (interior m p c v) (dt k) ^ k

theorem clockStep_limit (m : ℕ) (c : ℝ) (n p : ℕ) (u v : ℝ) :
    Tendsto (clockStep m c n p u v) atTop (𝓝 (exp (grouped m c n p u v))) :=
  gateStep_limit _ _ _ _

theorem clock_contract (hc : 0 ≤ c) (u v : ℝ) (B : Coord n → Mat (Column m p) ℂ) (k : ℕ) :
    (clockStep m c n p u v k * tensor B).trace =
      (cycleProd (fun x => seamColumn u x (columnMat k c v (B x)))).trace := by
  rw [clockStep,time_gateStep _ _ _ _ _ _ _ (weight_product (p := p) (n := n) hc k u)]
  apply congrArg Matrix.trace
  congr 1
  · exact Subsingleton.elim _ _
  funext x
  apply Matrix.ext
  intro s t
  rw [Matrix.of_apply,seamColumn,Matrix.of_apply,columnMat,Matrix.of_apply,right_product,
    show (∏ i, (rootWeight k c (s i) : ℂ)) = (recordWeight c s : ℂ) from
      (Complex.ofReal_prod _ _).symm]
  unfold tickMap
  ring

theorem transfer_limit (hc : 0 ≤ c) (m n p : ℕ) (u v : ℝ) :
    Tendsto (fun k => (cycleProd (n := n) (fun x => seamColumn u x (TM m p k c v))).trace)
      atTop (𝓝 (boxZ m c n p u v : ℂ)) := by
  rw [boxZ,netZ_complex m c (grid_noloop n p) (tag_paired _),
    rename_partition _ (grouped_eq m c n p u v)]
  have ht := (traceLinearMap (Coord n → Column m p) ℂ ℂ).continuous_of_finiteDimensional
    |>.continuousAt.tendsto.comp (clockStep_limit m c n p u v)
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  simpa only [tensor_one,mul_one] using! clock_contract hc u v
    (fun _ : Coord n => (1 : Mat (Column m p) ℂ)) k

theorem tm_limit (hc : 0 ≤ c) (m n p : ℕ) (v : ℝ) :
    Tendsto (fun k => ((TM m p k c v) ^ side n).trace) atTop (𝓝 (boxZ m c n p 0 v : ℂ)) := by
  have he (x : Coord n) (k : ℕ) : seamColumn 0 x (TM m p k c v) = TM m p k c v := by
    ext s t; simp [seamColumn,vAngles,phase]
  simpa only [he,cycle_const] using transfer_limit hc m n p 0 v

end QXY
