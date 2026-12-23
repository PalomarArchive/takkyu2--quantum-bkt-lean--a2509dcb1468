module

public import QXY.SymmetricPart
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Duhamel differentiation and a volume-independent cost per perturbed bond. -/

@[expose] public section
noncomputable section

open Classical Filter Topology Matrix NormedSpace intervalIntegral
open scoped Matrix.Norms.Operator

namespace QXY

variable {I : Type} [Fintype I] [DecidableEq I]

def bridge (A B C : Matrix I I ℝ) (t : ℝ) :=
  exp (t • A) * B * exp ((1-t) • C)

def duhamel (A B C : Matrix I I ℝ) : Matrix I I ℝ :=
  ∫ t in (0 : ℝ)..1, bridge A B C t

@[fun_prop] theorem mexp_cont : Continuous (exp : Matrix I I ℝ → Matrix I I ℝ) :=
  exp_continuous

theorem bridge_cont (A B C : Matrix I I ℝ) : Continuous (bridge A B C) := by
  unfold bridge
  fun_prop

theorem duhamel_cont (I : Type) [Fintype I] [DecidableEq I] :
    Continuous (fun p : Matrix I I ℝ × Matrix I I ℝ × Matrix I I ℝ =>
      duhamel p.1 p.2.1 p.2.2) := by
  apply continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : Matrix I I ℝ × Matrix I I ℝ × Matrix I I ℝ => bridge p.1 p.2.1 p.2.2)
  unfold Function.uncurry bridge
  fun_prop

theorem bridge_deriv (A B C : Matrix I I ℝ) (t : ℝ) :
    HasDerivAt (bridge A B C) (bridge A (A*B-B*C) C t) t := by
  have he := ((hasDerivAt_exp_smul_const A t).mul_const B).fun_mul
    ((hasDerivAt_exp_smul_const' C (1-t)).scomp t ((hasDerivAt_id' t).const_sub 1))
  unfold bridge
  simpa only [Function.comp_def, neg_smul, one_smul, sub_eq_add_neg, mul_neg, neg_mul, mul_add,
    add_mul, mul_assoc] using! he

theorem duhamel_eval (A B C : Matrix I I ℝ) :
    duhamel A (A*B-B*C) C = exp A * B - B * exp C := by
  have h := integral_eq_sub_of_hasDerivAt (fun t _ => bridge_deriv A B C t)
    ((bridge_cont _ _ _).intervalIntegrable (0 : ℝ) 1)
  simpa only [duhamel, bridge, sub_self, sub_zero, zero_smul, one_smul, exp_zero, one_mul,
    mul_one] using! h

theorem duhamel_delta (A C : Matrix I I ℝ) :
    duhamel A (A-C) C = exp A - exp C := by simpa using duhamel_eval A 1 C

theorem duhamel_smul (r : ℝ) (A B C : Matrix I I ℝ) :
    duhamel A (r • B) C = r • duhamel A B C := by
  simp only [duhamel, bridge, Matrix.mul_smul, Matrix.smul_mul, integral_smul]

theorem duhamel_deriv {Q : ℝ → Matrix I I ℝ} {x : ℝ} {B : Matrix I I ℝ} (h : HasDerivAt Q B x) :
    HasDerivAt (fun y => exp (Q y)) (duhamel (Q x) B (Q x)) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hu := (duhamel_cont I).continuousAt.tendsto.comp
    ((h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))).prodMk_nhds
      ((hasDerivAt_iff_tendsto_slope.mp h).prodMk_nhds (tendsto_const_nhds (x := Q x))))
  refine hu.congr' ?_
  filter_upwards with y
  simp only [Function.comp_apply, slope, vsub_eq_sub, duhamel_smul, duhamel_delta]

theorem bridge_trace (A B : Matrix I I ℝ) (t : ℝ) :
    (bridge A B A t).trace = (exp A * B).trace := by
  rw [bridge, trace_mul_cycle,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
    ← add_smul, sub_add_cancel, one_smul]

theorem duhamel_trace (A B : Matrix I I ℝ) : (duhamel A B A).trace = (exp A * B).trace := by
  have e := (traceLinearMap I ℝ ℝ).toContinuousLinearMap.intervalIntegral_comp_comm
    ((bridge_cont A B A).intervalIntegrable (0 : ℝ) 1 (μ := MeasureTheory.volume))
  change (∫ t in (0 : ℝ)..1, (bridge A B A t).trace) = (duhamel A B A).trace at e
  rw [← e]
  simp [bridge_trace]

theorem pressure_deriv {Q : ℝ → Matrix I I ℝ} {x : ℝ} {B : Matrix I I ℝ} (h : HasDerivAt Q B x) :
    HasDerivAt (fun y => (exp (Q y)).trace) (exp (Q x) * B).trace x := by
  rw [← duhamel_trace]
  exact (traceLinearMap I ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (duhamel_deriv h)

theorem pressure_cost {A B : Matrix I I ℝ} {r : ℝ}
    (ha : A.IsSymm) (hb : B.IsSymm) (hr : Bound B r) :
    (exp (A+B)).trace ≤ Real.exp r * (exp A).trace := by
  let f (x : ℝ) := (exp (A + x • B)).trace
  have h (x : ℝ) : HasDerivAt f (exp (A + x • B) * B).trace x :=
    pressure_deriv (by simpa only [one_smul] using!
      (((hasDerivAt_id' x).smul_const B).const_add A))
  let g (x : ℝ) := Real.exp (r*(1-x)) * f x
  have hg (x : ℝ) : HasDerivAt g
      (Real.exp (r*(1-x)) * ((exp (A + x • B) * B).trace - r * f x)) x := by
    have he := (((hasDerivAt_id' x).const_sub 1).const_mul r).exp.fun_mul (h x)
    convert he using 1
    ring
  have hg' : Antitone g := by
    apply antitone_of_deriv_nonpos (fun x => (hg x).differentiableAt)
    intro x
    rw [(hg x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (symmetric_insertion hr (ha.add (hb.smul x))))
  simpa only [g, f, one_smul, zero_smul, add_zero, sub_self, sub_zero, mul_zero, mul_one,
    Real.exp_zero, one_mul] using hg' (show (0:ℝ) ≤ 1 by norm_num)

end QXY
