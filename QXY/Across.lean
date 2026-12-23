module

public import QXY.TiltCurve
import Mathlib.Tactic.Linarith

/-! Geometry of the periodic maximum metric and the separated cuts.
The integer offset is floor(L/2) minus one. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

variable {n k : ℕ}

theorem rad_repr (x : Coord n) : x = (rad x : Coord n) ∨ x = -(rad x : Coord n) := by
  unfold rad
  rcases le_total x.val (side n - x.val) with h|h
  · left
    rw [min_eq_left h,ZMod.natCast_zmod_val]
  right
  rw [min_eq_right h,Nat.cast_sub (ZMod.val_lt x).le,ZMod.natCast_self,
    ZMod.natCast_zmod_val,zero_sub,neg_neg]

theorem rad_shift (x : Coord n) (k : ℕ) :
    rad (x+(k:Coord n)) ≤ rad x+k ∧ rad (x-(k:Coord n)) ≤ rad x+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,← sub_sub]
    have h₁ := rad_step (x+(k:Coord n))
    have h₂ := rad_step (x-(k:Coord n)-1)
    rw [sub_add_cancel] at h₂
    omega

theorem rad_triangle (x y : Coord n) : rad (x+y) ≤ rad x + rad y := by
  rcases rad_repr y with e|e
  · exact (congrArg (fun z => rad (x+z)) e).trans_le (rad_shift x _).1
  refine (congrArg (fun z => rad (x+z)) e).trans_le ?_
  simpa only [sub_eq_add_neg] using (rad_shift x (rad y)).2

theorem R_triangle (x y : Site n) : R (x+y) ≤ R x + R y := by
  simp only [R,Prod.fst_add,Prod.snd_add]
  have h := rad_triangle x.1 y.1
  have h' := rad_triangle x.2 y.2
  omega

def across (n : ℕ) := side n / 2 - 1

theorem across_lt (n : ℕ) : across n + 1 < side n := by unfold across side; omega

theorem line_weight (k : ℕ) (e : Bond n) : |gateLine k e| ≤ 1 := by
  rw [gateLine]; split <;> simp

theorem line_spec {e : Bond n} (h : gateLine k e ≠ 0) : e.2 = false ∧ e.1.1.val = k := by
  by_contra h'
  exact h (ite_eq_right h')

theorem line_size (n k : ℕ) : supportSize (n := n) (gateLine k) ≤ side n := by
  let s := univ.filter fun e : Bond n => gateLine k e ≠ 0
  have hi : Set.InjOn (fun e : Bond n => e.1.2) s := by
    intro e he f hf hef
    obtain ⟨he',hx⟩ := line_spec (mem_filter.mp he).2
    obtain ⟨hf',hy⟩ := line_spec (mem_filter.mp hf).2
    exact Prod.ext (Prod.ext ((ZMod.val_injective (side n)) (hx.trans hy.symm)) hef)
      (he'.trans hf'.symm)
  change s.card ≤ _
  rw [← card_image_of_injOn hi]
  simpa only [Coord,ZMod.card] using card_le_univ (s.image fun e => e.1.2)

theorem across_rad {x y : Coord n} (hx : x.val = side n-1 ∨ x.val = 0)
    (hy : y.val = across n ∨ y.val = across n+1) : across n ≤ rad (y-x) := by
  rcases hx with hx|hx
  · have he : x + 1 = 0 := by
      rw [← ZMod.val_eq_zero,plus_one_val,ite_eq_left (by unfold side at *; omega)]
    rw [show y-x = y+1 by rw [eq_neg_of_add_eq_zero_left he,sub_neg_eq_add],rad,
      plus_one_val]
    unfold across side at *
    split <;> omega
  rw [(ZMod.val_eq_zero x).mp hx,sub_zero,rad]
  unfold across side at *
  omega

theorem line_gap {e f : Bond n} (he : gateLine (side n - 1) e ≠ 0)
    (hf : gateLine (across n) f ≠ 0) (x y : Site n) (hx : x = e.1 ∨ x = tip e)
    (hy : y = f.1 ∨ y = tip f) : across n ≤ R (y-x) := by
  obtain ⟨he,hx'⟩ := line_spec he
  obtain ⟨hf,hy'⟩ := line_spec hf
  refine le_trans (across_rad (x := x.1) (y := y.1) ?_ ?_) (le_max_left _ _)
  · rcases hx with rfl|rfl
    · exact Or.inl hx'
    right
    simp only [tip,Prod.fst_add,he,step,Bool.false_eq_true,ite_false,plus_one_val]
    rw [ite_eq_left (by unfold side at *; omega)]
  rcases hy with rfl|rfl
  · exact Or.inl hy'
  right
  simp only [tip,Prod.fst_add,hf,step,Bool.false_eq_true,ite_false,plus_one_val,hy']
  rw [ite_eq_right (ne_of_lt (across_lt _))]

end QXY
