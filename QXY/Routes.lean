module

public import QXY.Growth
public import QXY.Codes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deleting the diagonal symbols leaves the same charge and winding constraints as for spin paths. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix

variable {m n ν : ℕ} {s : ℝ} {u : Site n → ℝ} {v : List (Glyph n)}
  {E : Type} [AddCommGroup E]

theorem run_shift (m ν : ℕ) (s : ℝ) (u : Site n → ℝ) (f : Site n → E)
    (v : List (Glyph n)) :
    Shift (charge f) (run m ν s u v) (transfer f (arcs v)) := by
  induction v with
  | nil => exact shift_one _
  | cons a v ih =>
    change Shift _ (letter m ν s u a * run m ν s u v) _
    rcases a with e|x
    · exact (move_shift m f _ _).mul ih
    have h : Shift (charge f) (letter m ν s u (.inr x)) 0 := by
      intro σ τ h
      rw [stay_eq,diagonal_apply] at h
      split at h
      · next he => rw [he,sub_self]
      contradiction
    rw [arcs_site,← zero_add (transfer ..)]
    exact h.mul ih

theorem open_transfer (f : Site n → E) {x y : Site n}
    (h : (run m ν s u v * move m x y).trace ≠ 0) :
    transfer f (arcs v) = f y - f x := by
  have he := ((run_shift m ν s u f v).mul (move_shift m f x y)).closed h
  rw [← neg_sub,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

theorem closed_balanced (ht : (run m ν s u v).trace ≠ 0) : Balanced (arcs v) :=
  fun f => (run_shift m ν s u f v).closed ht

theorem codes_open (x : Site n) (ht : (run m ν s u v * move m 0 x).trace ≠ 0) :
    ∃ d : Code (R x), (follow (0 : Site n) (R x) d).Nodup ∧
      follow (0 : Site n) (R x) d ⊆ arcs v := by
  have h : Routes (arcs v) 0 x := fun f => open_transfer f ht
  obtain ⟨a,hv,hw,nd,_⟩ := h.trail
  obtain ⟨d,hd⟩ := hw.code (k := R x) (by simpa [R_zero] using hw.length)
  exact ⟨d,nd.sublist hd,fun _ h' => hv (hd.subset h')⟩

theorem codes_closed (i : Bool) (ht : (run m ν s u v).trace ≠ 0)
    (hw : wind i (arcs v) ≠ 0) :
    ∃ p : Site n × Code (side n), (follow p.1 (side n) p.2).Nodup ∧
      follow p.1 (side n) p.2 ⊆ arcs v := by
  obtain ⟨x,a,hv,g,nd,hk⟩ := winding_trail i (closed_balanced ht) hw
  obtain ⟨d,hd⟩ := g.code hk
  exact ⟨(x,d),nd.sublist hd,fun _ h' => hv (hd.subset h')⟩

end QXY.Bose
