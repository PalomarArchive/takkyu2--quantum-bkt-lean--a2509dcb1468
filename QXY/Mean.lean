module

public import QXY.PhaseGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive linear expectation for the finite exploration tree. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

structure Mean (X : Type) where
  apply : (X → ℝ) → ℝ
  const : ∀ a, apply (fun _ => a) = a
  add : ∀ f g, apply (fun x => f x + g x) = apply f + apply g
  scale : ∀ a f, apply (fun x => a*f x) = a * apply f
  mono : ∀ {f g : X → ℝ}, (∀ x, f x ≤ g x) → apply f ≤ apply g

instance {X : Type} : CoeFun (Mean X) (fun _ => (X → ℝ) → ℝ) where
  coe := Mean.apply

variable {X Y : Type}

def atom (x : X) : Mean X where
  apply f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h x

def lottery (A B : Mean X) : Mean X where
  apply f := mix (A f) (B f)
  const a := by rw [A.const,B.const,mix_self]
  add f g := by rw [A.add,B.add]; unfold mix; ring
  scale a f := by rw [A.scale,B.scale]; unfold mix; ring
  mono h := mix_mono (A.mono h) (B.mono h)

def Mean.bind (A : Mean X) (B : X → Mean Y) : Mean Y where
  apply f := A (fun x => B x f)
  const a := by simp only [Mean.const]
  add f g := by simp only [Mean.add]
  scale a f := by simp only [Mean.scale]
  mono h := A.mono fun x => (B x).mono h

def Mean.map (A : Mean X) (f : X → Y) := A.bind fun x => atom (f x)

theorem Mean.sub (A : Mean X) (f g : X → ℝ) :
    A (fun x => f x - g x) = A f - A g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (A.add f (fun x => -1*g x)).trans (congrArg (A f + ·) (A.scale (-1) g))

theorem Mean.scale_right (A : Mean X) (a : ℝ) (f : X → ℝ) :
    A (fun x => f x*a) = A f * a := by
  simp only [mul_comm _ a,A.scale]

theorem Mean.total (A : Mean X) (f : Y → X → ℝ) (s : Finset Y) :
    A (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, A (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Mean.const]
  | @insert i s hi ih => simp only [sum_insert hi,Mean.add,ih]

theorem Mean.congr (A : Mean X) {f g : X → ℝ} (h : ∀ x, f x = g x) : A f = A g :=
  congrArg A.apply (funext h)

theorem Mean.nonneg (A : Mean X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ A f :=
  (A.const _).symm.le.trans (A.mono h)

variable [DecidableEq X]

def roll : List X → Mean (Finset X)
  | [] => atom ∅
  | x :: xs => lottery (roll xs) ((roll xs).map (fun S => insert x S))

theorem roll_nil (f : Finset X → ℝ) : roll [] f = f ∅ := by rw [roll]; rfl

theorem roll_cons (x : X) (xs : List X) (f : Finset X → ℝ) :
    roll (x :: xs) f = mix (roll xs f) (roll xs (fun S => f (insert x S))) := by
  rw [roll]; rfl

theorem roll_mono (xs : List X) {f g : Finset X → ℝ}
    (h : ∀ S, (∀ x ∈ S, x ∈ xs) → f S ≤ g S) : roll xs f ≤ roll xs g := by
  induction xs generalizing f g with
  | nil =>
    rw [roll_nil,roll_nil]
    exact h ∅ (by simp)
  | cons x xs ih =>
    rw [roll_cons,roll_cons]
    refine mix_mono (ih fun S hS => h S (fun y hy => List.mem_cons_of_mem _ (hS y hy))) ?_
    refine ih fun S hS => h (insert x S) ?_
    intro y hy
    exact List.mem_cons.mpr ((mem_insert.mp hy).imp_right (hS y))

theorem roll_congr (xs : List X) {f g : Finset X → ℝ}
    (h : ∀ S, (∀ x ∈ S, x ∈ xs) → f S = g S) : roll xs f = roll xs g :=
  le_antisymm (roll_mono xs fun S hS => (h S hS).le) (roll_mono xs fun S hS => (h S hS).ge)

end QXY.Ray
