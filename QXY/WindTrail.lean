module

public import QXY.Trail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A nonzero winding in a balanced multiset forces an edge-simple directed circuit. -/

@[expose] public section
noncomputable section

open Classical

namespace QXY

variable {n : ℕ} {u v w : List (Arc n)}

def drift (i : Bool) (a : Arc n) : ℤ :=
  if a.1.2 = i then (if a.2 then -1 else 1) else 0

def liftCoord (i : Bool) (x : Site n) : ℤ := (coord i x).val

theorem drift_bound (i : Bool) (a : Arc n) : |drift i a| ≤ 1 := by
  unfold drift
  split_ifs <;> simp

theorem drift_eq (i : Bool) (a : Arc n) :
    drift i a = gradient (liftCoord i) a + side n * cross i a := by
  rcases a with ⟨e,b⟩
  by_cases he : e.2 = i
  · have h : coord i (tip e) = coord i e.1 + 1 := by rw [coord_tip, ite_eq_left he]
    cases b <;> simp only [drift, gradient, cross, src, dst, liftCoord, he, Bool.false_eq_true,
      ite_true, ite_false, true_and, h, plus_one_val] <;> split <;> simp only [mul_neg, mul_one, mul_zero,
        Nat.cast_add, Nat.cast_zero, Nat.cast_one] <;> unfold side at * <;> omega
  · have h : coord i (tip e) = coord i e.1 := by rw [coord_tip, ite_eq_right he, add_zero]
    cases b <;> simp [drift, gradient, cross, src, dst, liftCoord, he, h]

def displacement (i : Bool) (u : List (Arc n)) : ℤ := (u.map (drift i)).sum

theorem displacement_eq (i : Bool) (u : List (Arc n)) :
    displacement i u = transfer (liftCoord i) u + side n * wind i u := by
  induction u with
  | nil => simp [displacement, transfer, wind]
  | cons a u h =>
    change drift i a + displacement i u = gradient (liftCoord i) a + transfer (liftCoord i) u +
      (side n : ℤ) * (cross i a + wind i u)
    rw [drift_eq, h]
    ring

theorem displacement_bound (i : Bool) (u : List (Arc n)) :
    |displacement i u| ≤ (u.length : ℤ) := by
  induction u with
  | nil => simp [displacement]
  | cons a u h =>
    change |drift i a + displacement i u| ≤ _
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (u.length : ℤ)]
    exact (abs_add_le _ _).trans (add_le_add (drift_bound i a) h)

theorem circuit_length (i : Bool) {x : Site n} (h : Walk x u x) (hw : wind i u ≠ 0) :
    side n ≤ u.length := by
  have e := displacement_bound i u
  rw [displacement_eq, h.transfer, sub_self, zero_add, abs_mul, abs_of_nonneg
    (Nat.cast_nonneg (side n) : (0 : ℤ) ≤ _)] at e
  have hw' : (1 : ℤ) ≤ |wind i u| := by rw [le_abs]; omega
  exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg _) hw').trans e

def Balanced (u : List (Arc n)) := ∀ f : Site n → ℤ, transfer f u = 0

theorem cycle_piece (a : Arc n) (h : Balanced (a::u)) :
    ∃ v w, (a :: u).Perm ((a :: v) ++ w) ∧
      Walk (src a) (a::v) (src a) ∧ (a::v).Nodup ∧ Balanced w := by
  have e : Routes u (dst a) (src a) := by
    intro f
    have g := h f
    change f (dst a) - f (src a) + transfer f u = 0 at g
    omega
  obtain ⟨v,hv,hw,nd,ha⟩ := e.trail
  obtain ⟨w,he⟩ := split_subword nd hv
  have p : (a::u).Perm ((a::v) ++ w) := he.cons a
  have g : Walk (src a) (a::v) (src a) := .cons hw
  refine ⟨v,w,p,g,.cons (fun hy => ha a hy rfl) nd,?_⟩
  intro f
  have t := h f
  rw [transfer, (p.map _).sum_eq, List.map_append, List.sum_append] at t
  change transfer f (a::v) + transfer f w = 0 at t
  rwa [g.transfer, sub_self, zero_add] at t

theorem winding_trail (i : Bool) {u : List (Arc n)} (h : Balanced u) (hw : wind i u ≠ 0) :
    ∃ x v, v ⊆ u ∧ Walk x v x ∧ v.Nodup ∧ side n ≤ v.length := by
  match u with
  | [] => exact False.elim (hw rfl)
  | a::u =>
    obtain ⟨v,w,p,g,nd,hb⟩ := cycle_piece a h
    by_cases hv : wind i (a::v) = 0
    · have e : wind i w ≠ 0 := by
        intro he
        apply hw
        rw [wind, (p.map _).sum_eq, List.map_append, List.sum_append]
        exact (congrArg₂ (· + ·) hv he).trans (zero_add _)
      have hp := p.length_eq
      simp only [List.length_append, List.length_cons] at hp
      have hh : w.length < (a::u).length := by rw [List.length_cons]; omega
      obtain ⟨x,t,ht,hs⟩ := winding_trail i hb e
      exact ⟨x,t, fun _ h' => p.mem_iff.mpr (List.mem_append.mpr (Or.inr (ht h'))), hs⟩
    exact ⟨src a,a::v, fun _ h' => p.mem_iff.mpr (List.mem_append.mpr (Or.inl h')),
      g,nd,circuit_length i g hv⟩
termination_by u.length
decreasing_by exact hh

end QXY
