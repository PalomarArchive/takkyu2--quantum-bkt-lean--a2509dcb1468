module

public import QXY.Model

/-! Geometry and the signed seam cocycle on every torus, including odd sides. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

variable {n : ℕ}

theorem card_site (n : ℕ) : Fintype.card (Site n) = side n ^ 2 := by
  rw [Fintype.card_prod, ZMod.card, sq]

theorem card_bond (n : ℕ) : Fintype.card (Bond n) = 2 * side n ^ 2 := by
  rw [Fintype.card_prod, card_site, Fintype.card_bool, mul_comm]

theorem card_state (m n : ℕ) :
    Fintype.card (State m n) = (m + 2) ^ (side n ^ 2) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_site]

theorem coord_add (i : Bool) (x y : Site n) :
    coord i (x + y) = coord i x + coord i y := by cases i <;> rfl

theorem coord_step (i j : Bool) :
    coord (n := n) i (step j) = if j = i then 1 else 0 := by
  cases i <;> cases j <;> rfl

theorem coord_tip (e : Bond n) (i : Bool) :
    coord i (tip e) = coord i e.1 + if e.2 = i then 1 else 0 := by
  rw [tip, coord_add, coord_step]

theorem one_ne_zero_coord : (1 : Coord n) ≠ 0 := by
  rw [Ne, ZMod.one_eq_zero_iff]
  unfold side
  omega

theorem step_ne_zero (i : Bool) : (step i : Site n) ≠ 0 := by
  intro h
  have t := coord_step (n := n) i i
  rw [h, ite_eq_left rfl] at t
  exact one_ne_zero_coord (n := n) (by cases i <;> exact t.symm)

theorem tip_ne (e : Bond n) : tip e ≠ e.1 := by
  simpa [tip] using (step_ne_zero (n := n) e.2)

theorem step_inj : Function.Injective (step (n := n)) := by
  intro i j h
  by_contra hij
  have w := congrArg (coord j) h
  rw [coord_step, coord_step, ite_eq_right hij, ite_eq_left rfl] at w
  exact one_ne_zero_coord w.symm

theorem ordered_bond {e f : Bond n} (h : e.1 = f.1) (k : tip e = tip f) : e = f := by
  rw [tip, tip, h] at k
  exact Prod.ext h (step_inj (add_left_cancel k))

theorem reverse_impossible (e f : Bond n) (h : e.1 = tip f) : tip e ≠ f.1 := by
  intro k
  have t : (step f.2 + step e.2 : Site n) = 0 := by
    rw [tip, h, tip, add_assoc] at k
    exact add_left_cancel (k.trans (add_zero _).symm)
  have u := congrArg (coord e.2) t
  rw [coord_add, coord_step, coord_step, ite_eq_left rfl] at u
  have v : coord e.2 (0 : Site n) = 0 := by cases e.2 <;> rfl
  rw [v] at u
  split at u
  · have hw := congrArg ZMod.val u
    have ho : (1 : Coord n).val = 1 := ZMod.val_one'' (by unfold side; omega)
    rw [ZMod.val_add, ho, ZMod.val_zero, Nat.mod_eq_of_lt (by unfold side; omega)] at hw
    omega
  · rw [zero_add] at u
    exact one_ne_zero_coord u

def rev (a : Arc n) : Arc n := (a.1, !a.2)

@[simp] theorem rev_rev (a : Arc n) : rev (rev a) = a := by simp [rev]
@[simp] theorem src_rev (a : Arc n) : src (rev a) = dst a := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl
@[simp] theorem dst_rev (a : Arc n) : dst (rev a) = src a := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl
@[simp] theorem cross_rev (i : Bool) (a : Arc n) : cross i (rev a) = -cross i a := by
  rcases a with ⟨e, b⟩
  cases b <;> simp [cross, rev] <;> split <;> simp

theorem src_ne_dst (a : Arc n) : src a ≠ dst a := by
  rcases a with ⟨e, b⟩
  cases b
  · exact (tip_ne e).symm
  · exact tip_ne e

theorem val_one_coord : (1 : Coord n).val = 1 := ZMod.val_one'' (by unfold side; omega)

theorem plus_one_val (z : Coord n) :
    (z + 1).val = if z.val + 1 = side n then 0 else z.val + 1 := by
  have hz := z.val_lt
  rw [ZMod.val_add, val_one_coord]
  split
  · next h => rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cross_abs (i : Bool) (a : Arc n) : |cross i a| ≤ 1 := by
  unfold cross
  split_ifs <;> simp

theorem rad_size (z : Coord n) : 2 * rad z ≤ side n := by
  have := z.val_lt
  unfold rad
  omega

theorem rad_step (z : Coord n) :
    rad (z + 1) ≤ rad z + 1 ∧ rad z ≤ rad (z + 1) + 1 := by
  have := z.val_lt
  unfold rad
  rw [plus_one_val]
  split <;> omega

theorem R_zero : R (0 : Site n) = 0 := by simp [R, rad]
theorem R_size (x : Site n) : 2 * R x ≤ side n := by
  have h := rad_size x.1
  have k := rad_size x.2
  unfold R
  omega

theorem R_step (x : Site n) (i : Bool) :
    R (x + step i) ≤ R x + 1 ∧ R x ≤ R (x + step i) + 1 := by
  have h := rad_step x.1
  have k := rad_step x.2
  cases i <;> simp only [R, step, Bool.false_eq_true, ite_false, ite_true, Prod.fst_add,
    Prod.snd_add, add_zero] <;> omega

theorem R_arc (a : Arc n) : R (dst a) ≤ R (src a) + 1 := by
  rcases a with ⟨e, b⟩
  cases b
  · exact (R_step e.1 e.2).1
  · exact (R_step e.1 e.2).2

end QXY
