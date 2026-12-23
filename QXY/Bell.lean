module

public import QXY.LocalCone
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Local coordinates. A real basis in the difference variable and a circular basis
in the sum variable retain a common twist. Two real bases give the correlation signs. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Complex
open scoped Kronecker

namespace QXY

def branch (b : Bool) : Gen := if b then .down else .up

def chirality (b : Bool) : ℂ := if b then -I else I

def mixed {D : Type} (T : Letter → Mat D ℂ) (a : Color) :=
  let x := T (false,branch a.2)
  let y := T (true,branch a.2)
  if a.1 then chirality a.2 • (x - y) else x+y

def cartesian {D : Type} (T : Letter → Mat D ℂ) (a : Color) :=
  let x := mixed T (a.1,false)
  let y := mixed T (a.1,true)
  if a.2 then I • (x-y) else x+y

theorem linked_mixed (m : ℕ) (a : Color) :
    Linked m (mixed (physical m) a) (mixed fundamental a) := by
  have e := Linked.gen (m := m) (false,branch a.2)
  have f := Linked.gen (m := m) (true,branch a.2)
  unfold mixed
  dsimp only
  split
  · exact (e.sub f).smul _
  exact e.add f

theorem linked_cartesian (m : ℕ) (a : Color) :
    Linked m (cartesian (physical m) a) (cartesian fundamental a) := by
  have e := linked_mixed m (a.1,false)
  have f := linked_mixed m (a.1,true)
  unfold cartesian
  dsimp only
  split
  · exact (e.sub f).smul _
  exact e.add f

def mixU : Mat Color ℂ := Matrix.of (four
  (four 1 0 0 0) (four 0 1 1 0) (four 0 I (-I) 0) (four 0 0 0 1))

def mixV : Mat Color ℂ := Matrix.of (four
  (four 1 0 0 0) (four 0 (1/2) (-I/2) 0) (four 0 (1/2) (I/2) 0) (four 0 0 0 1))

def cartU : Mat Color ℂ := Matrix.of (four
  (four 1 0 0 1) (four 0 1 1 0) (four 0 I (-I) 0) (four I 0 0 (-I)))

def cartV : Mat Color ℂ := Matrix.of (four
  (four (1/2) 0 0 (-I/2)) (four 0 (1/2) (-I/2) 0)
  (four 0 (1/2) (I/2) 0) (four (1/2) 0 0 (I/2)))

def legA (a : Bool) : Color := (a,!a)
def legB (b : Bool) : Color := (b,b)

def mixEdge (a : Color) : Mat Color ℝ := Matrix.of fun x y =>
  if x = legA a.1 ∧ y = legB a.2 then 2 else
  if x = legB (!a.2) ∧ y = legA a.1 then 1 else 0

def cartEdge (a : Color) : Mat Color ℝ := Matrix.of fun x y =>
  if x = legA a.1 ∧ y = legB a.2 ∨ x = legB a.2 ∧ y = legA a.1 then 2 else 0

theorem mixEdge_nn (a : Color) : PositiveEntries (mixEdge a) := by
  intro x y; rw [mixEdge,Matrix.of_apply]; split_ifs <;> norm_num

theorem cartEdge_nn (a : Color) : PositiveEntries (cartEdge a) := by
  intro x y; rw [cartEdge,Matrix.of_apply]; split_ifs <;> norm_num

theorem color_ext {M N : Mat Color ℂ} (h : ∀ a b c d, M (a,b) (c,d) = N (a,b) (c,d)) :
    M = N := by ext ⟨a,b⟩ ⟨c,d⟩; exact h a b c d

theorem mix_inv : mixU * mixV = 1 := by
  apply color_ext
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mixU,mixV,four] <;>
    ring_nf; simp [I_sq]

theorem cart_inv : cartU * cartV = 1 := by
  apply color_ext
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,cartU,cartV,four] <;>
    ring_nf <;> simp [I_sq]

theorem complexify_apply {D : Type} [Fintype D] [DecidableEq D] (M : Mat D ℝ) (a b : D) :
    complexify M a b = Complex.ofReal (M a b) := rfl

end QXY
