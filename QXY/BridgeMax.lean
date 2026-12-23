module

public import QXY.Pressure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-generator trace estimate from reflection in imaginary time. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

theorem mid_bound {f : ℝ → ℝ} (hc : Continuous f)
    (hm : ∀ x y, 2 * f ((x+y)/2) ≤ f x + f y)
    {t c : ℝ} (h₀ : f 0 ≤ c) (ht : f t ≤ c) {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) : f x ≤ c := by
  obtain ⟨u,hu,hh⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (hx.trans hxt)) hc.continuousOn
  refine le_trans (hh (show x ∈ Set.Icc 0 t from ⟨hx,hxt⟩)) ?_
  rcases le_total (2*u) t with h|h
  · have hd := hm 0 (2*u)
    rw [show (0+2*u)/2 = u by ring] at hd
    have h' : f (2*u) ≤ f u := hh ⟨by linarith [hu.1],h⟩
    linarith
  have hd := hm (2*u-t) t
  rw [show (2*u-t+t)/2 = u by ring] at hd
  have h' : f (2*u-t) ≤ f u := hh ⟨by linarith,by linarith [hu.2]⟩
  linarith

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} {r t : ℝ}

def crossTime (A B : Matrix I I ℝ) (r t x : ℝ) :=
  Real.exp (r*x) * (exp (x • A) * exp ((t-x) • B)).trace

def halfBridge (A B : Matrix I I ℝ) (r t x : ℝ) :=
  Real.exp (r*(x/2)) • (exp ((x/2) • A) * exp (((t-x)/2) • B))

theorem merge_exp (A : Matrix I I ℝ) (x y : ℝ) :
    exp (x • A) * exp (y • A) = exp ((x+y) • A) := by
  rw [add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)]

theorem half_trace (ha : A.IsSymm) (hb : B.IsSymm) (r t x y : ℝ) :
    (halfBridge A B r t x * (halfBridge A B r t y)ᵀ).trace =
      crossTime A B r t ((x+y)/2) := by
  rw [halfBridge,halfBridge,transpose_smul,transpose_mul,← Matrix.exp_transpose,
    ← Matrix.exp_transpose,transpose_smul,transpose_smul,ha.eq,hb.eq,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← Real.exp_add,← mul_assoc,
    Matrix.mul_assoc (exp ((x/2) • A)) (exp (((t-x)/2) • B)) (exp (((t-y)/2) • B)),
    merge_exp,trace_mul_cycle,merge_exp]
  rw [show r*(x/2)+r*(y/2) = r*((x+y)/2) by ring,
    show y/2+x/2=(x+y)/2 by ring,
    show (t-x)/2+(t-y)/2=t-(x+y)/2 by ring]
  rfl

theorem cross_mid (ha : A.IsSymm) (hb : B.IsSymm) (r t x y : ℝ) :
    2 * crossTime A B r t ((x+y)/2) ≤ crossTime A B r t x + crossTime A B r t y := by
  have h := Board.schwarz (halfBridge A B r t x) (halfBridge A B r t y)ᵀ
  rw [transpose_transpose,half_trace ha hb,half_trace ha hb,half_trace ha hb,
    show (x+x)/2=x by ring,show (y+y)/2=y by ring] at h
  exact h

theorem trace_bridge_bound (ha : A.IsSymm) (hb : B.IsSymm)
    (ht : Real.exp (r*t) * (exp (t • A)).trace ≤ (exp (t • B)).trace)
    {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    Real.exp (r*x) * (exp (x • A) * exp ((t-x) • B)).trace ≤ (exp (t • B)).trace := by
  refine mid_bound (f := crossTime A B r t) ?_ (cross_mid ha hb r t) ?_ ?_ hx hxt
  · unfold crossTime trace
    simp only [diag_apply]
    fun_prop
  · simp [crossTime]
  simpa [crossTime] using ht

end QXY.Ray
