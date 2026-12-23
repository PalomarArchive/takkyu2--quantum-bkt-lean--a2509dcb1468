module

public import QXY.SymTrace
import Mathlib.Tactic.Ring

/-! Two commuting spin algebras. Traces of words obey cyclicity and the local swap identity. -/

@[expose] public section
noncomputable section

open Classical Matrix

namespace QXY

inductive Gen where
  | up | down | z
  deriving DecidableEq

instance : Fintype Gen := ⟨{.up,.down,.z},by intro a; cases a <;> simp⟩

abbrev Letter := Bool × Gen

def axisZ (a : Letter) : Letter := (a.1, .z)

def spinCharge : Gen → ℂ
  | .up => -2
  | .down => 2
  | .z => 0

def coeffGen : Gen → Gen → ℂ
  | .up, .down => 1
  | .down, .up => -1
  | a, .z => spinCharge a
  | .z, b => -spinCharge b
  | _, _ => 0

def coefficient (a b : Letter) := if a.1 = b.1 then coeffGen a.2 b.2 else 0

def bracket (a b : Letter) : Letter :=
  if a.2 = .z then b else if b.2 = .z then a else axisZ a

def weightGen : Gen → ℕ
  | .z => 0
  | _ => 1

def degree (w : List Letter) := (w.map (fun a => weightGen a.2)).sum

@[simp] theorem degree_cons (a : Letter) (w : List Letter) :
    degree (a::w) = weightGen a.2 + degree w := rfl

@[simp] theorem degree_append (w u : List Letter) :
    degree (w++u) = degree w + degree u := by simp [degree]

theorem degree_perm {w u : List Letter} (hp : w.Perm u) : degree w = degree u :=
  (hp.map _).sum_eq

structure CyclicWord (t : List Letter → ℂ) : Prop where
  cycle : ∀ a w, t (a::w) = t (w ++ [a])
  swap : ∀ p a b q, t (p ++ a::b::q) - t (p ++ b::a::q) =
    coefficient a b * t (p ++ bracket a b :: q)

theorem CyclicWord.sub {t s : List Letter → ℂ} (h : CyclicWord t) (g : CyclicWord s) :
    CyclicWord (fun w => t w - s w) := by
  constructor
  · intro a w; rw [h.cycle,g.cycle]
  intro p a b q
  rw [sub_sub_sub_comm, h.swap, g.swap, mul_sub]

variable {D : Type} [Fintype D] [DecidableEq D]

def SpinAction (T : Letter → Mat D ℂ) : Prop := ∀ a b,
  T a * T b - T b * T a = coefficient a b • T (bracket a b)

theorem SpinAction.lift {T : Letter → Mat D ℂ} (h : SpinAction T) (k : ℕ) :
    SpinAction (fun a => act k (T a)) := by
  intro a b
  rw [act_comm, h, act_smul]

def evalWord (T : Letter → Mat D ℂ) (w : List Letter) := (w.map T).prod

theorem cyclic_of_action {T : Letter → Mat D ℂ} (h : SpinAction T)
    (τ : Mat D ℂ →ₗ[ℂ] ℂ) (ht : ∀ a M, τ (T a * M) = τ (M * T a)) :
    CyclicWord (fun w => τ (evalWord T w)) := by
  constructor
  · intro a w
    simp only [evalWord, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_nil, mul_one, ht a]
  intro p a b q
  simp only [evalWord, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    ← map_sub, ← mul_sub, ← mul_assoc (T a), ← mul_assoc (T b), ← sub_mul, h a b,
    Matrix.smul_mul, Matrix.mul_smul, map_smul, smul_eq_mul]

theorem cyclic_trace {T : Letter → Mat D ℂ} (h : SpinAction T) :
    CyclicWord (fun w => (evalWord T w).trace) :=
  cyclic_of_action h (traceLinearMap D ℂ ℂ) (fun _ _ => trace_mul_comm _ _)

theorem cyclic_symTr {T : Letter → Mat D ℂ} (h : SpinAction T) (k : ℕ) :
    CyclicWord (fun w => symTr k (acted k T w)) :=
  cyclic_of_action (h.lift k) (symTr k) (fun a => symTr_cyclic (act_inv _ (T a)))

end QXY
