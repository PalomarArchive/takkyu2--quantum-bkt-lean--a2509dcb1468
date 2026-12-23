module

public import QXY.Response
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Translating the derivative of a real seam tilt to a different cut.
The two insertions then have disjoint supports, with no contact term. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

namespace QXY

variable {m n k : ℕ} {c : ℝ}

def gateLine (k : ℕ) (e : Bond n) : ℝ :=
  if e.2 = false ∧ e.1.1.val = k then 1 else 0

def strip (k : ℕ) (x : Site n) : ℝ := if x.1.val ≤ k then 1 else 0

theorem end_cross (a : Arc n) :
    (cross false a : ℝ) = directed (gateLine (side n - 1)) a := by
  have he : a.1.1.1.val+1 = side n ↔ a.1.1.1.val = side n - 1 := by unfold side; omega
  simp only [cross,coord,Bool.false_eq_true,ite_false,directed,gateLine,he]
  split_ifs <;> simp_all

theorem strip_grad (hk : k+1 < side n) (a : Arc n) :
    gradient (strip k) a = (cross false a:ℝ) - directed (gateLine k) a := by
  obtain ⟨⟨⟨x,y⟩,i⟩,b⟩ := a
  have hx := x.val_lt
  unfold side at hk
  cases i <;> cases b <;>
    simp [gradient,strip,cross,src,dst,tip,coord,directed,gateLine,step,plus_one_val] <;>
    split_ifs <;> first | norm_num; done | omega

theorem exclusive_line (hk : k+1 < side n) (a : Arc n) (he : directed (gateLine k) a ≠ 0) :
    cross false a = 0 := by
  rw [directed,gateLine] at he
  by_cases hx : a.1.1.1.val = k
  · simp [cross,coord,hx,show k ≠ n+3 by unfold side at hk; omega]
  simp [hx] at he

def realField (c t : ℝ) (a : Arc n) := c * Real.exp (t * cross false a)
def realTilt (m n : ℕ) (c t : ℝ) := gen m n (realField c t)
def tiltCurrent (m n : ℕ) (c t : ℝ) :=
  gen m n (fun a => realField c t a * (cross false a : ℝ))

@[simp] theorem realTilt_zero (m n : ℕ) (c : ℝ) : realTilt m n c 0 = kinetic m n c := by
  exact congrArg (gen m n) (show realField c 0 = (fun _ => c) by funext; simp [realField])

theorem tiltCurrent_zero (m n : ℕ) (c : ℝ) :
    tiltCurrent m n c 0 = force (n := n) m c (gateLine (side n - 1)) := by
  simp only [tiltCurrent,realField,zero_mul,Real.exp_zero,mul_one,end_cross,force_gen]

theorem current_shift (hk : k+1 < side n) (m : ℕ) (c t : ℝ) :
    tiltCurrent m n c t = commOp (chargeOp m (strip k)) (realTilt m n c t) +
      force m c (gateLine k) := by
  rw [realTilt,comm_gen,← force_gen,← gen_add,tiltCurrent]
  apply congrArg (gen m n)
  funext a
  rw [strip_grad hk]
  by_cases he : directed (gateLine k) a = 0
  · simp [he]
  simp [realField,exclusive_line hk a he]

theorem trace_comm_exp {I : Type} [Fintype I] [DecidableEq I] (A Q : Mat I ℝ) :
    (exp A * commOp Q A).trace = 0 := by
  have he : Commute A (exp A) := (Commute.refl A).exp_right
  rw [commOp,mul_sub,trace_sub,← Matrix.mul_assoc,trace_mul_cycle,he.eq,Matrix.mul_assoc,
    sub_self]

theorem realTilt_deriv (m n : ℕ) (c t : ℝ) :
    HasDerivAt (realTilt m n c) (tiltCurrent m n c t) t := by
  unfold realTilt tiltCurrent gen
  apply HasDerivAt.fun_sum
  intro a _
  have he := ((((hasDerivAt_id' t).mul_const (cross false a : ℝ)).exp).const_mul c).smul_const
    (hop m a)
  simpa only [realField,one_mul,mul_assoc] using! he

def tiltTrace (m n : ℕ) (c t : ℝ) := (exp (realTilt m n c t)).trace

theorem tiltTrace_deriv (hk : k+1 < side n) (m : ℕ) (c t : ℝ) :
    HasDerivAt (tiltTrace m n c) (exp (realTilt m n c t) * force m c (gateLine k)).trace t := by
  have h := pressure_deriv (realTilt_deriv m n c t)
  rw [current_shift hk,mul_add,trace_add,trace_comm_exp,zero_add] at h
  exact h

end QXY
