module

public import QXY.Glue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Double-cover bounds for rectangular tori. The two horizontal seam angles add. -/

@[expose] public section
noncomputable section

open Classical

namespace QXY

variable {m n p : ℕ} {c : ℝ}

def sheetPotential (u : ℝ) (x : Rect n p × Bool) : ℝ := if x.2 then -u else 0

theorem glue_phase (u v : ℝ) (a : Edge n p × Bool) :
    angles u v a.1 + (sheetPotential u (cover (gridNet n p) seamX a true) -
      sheetPotential u (cover (gridNet n p) seamX a false)) =
      angles (2*u) v (glueBond n p a) := by
  rw [glue_angles]
  rcases a with ⟨e,j⟩
  cases j <;> cases h : seamX e <;>
    simp [angles, sheetPotential,cover,switchSheet,h]; ring

theorem cover_box (m : ℕ) (c : ℝ) (n p : ℕ) (u v : ℝ) :
    netZ m c (cover (gridNet n p) seamX) (common (tag (angles u v))) =
      boxZ m c (twice n) p (2*u) v := by
  have he : common (tag (angles (n := n) (p := p) u v)) = tag (fun a => angles u v a.1) := rfl
  rw [he,netZ_gauge m c (cover (gridNet n p) seamX) (sheetPotential u) (ψ := fun a => angles (2*u) v (glueBond n p a))
    (glue_phase u v)]
  exact netZ_rename m c (glueSite n p) (glueBond n p) (u := tag (fun a => angles (2*u) v (glueBond n p a))) (v := tag (angles (2*u) v)) glue_net (fun _ _ => rfl)

theorem cover_free (m : ℕ) (c : ℝ) (n p : ℕ) :
    netZ m c (cover (gridNet n p) seamX) (neutral _) = freeZ m c (twice n) p := by
  have h := cover_box m c n p 0 0
  rw [show angles (n := n) (p := p) 0 0 = fun _ => 0 by funext; simp [angles],tag_zero,
    mul_zero] at h
  exact h

theorem double_upper (hc : 0 ≤ c) (m n p : ℕ) :
    freeZ m c (twice n) p ≤ freeZ m c n p ^ 2 := by
  rw [← cover_free,freeZ_eq]
  exact cover_upper (grid_noloop n p) hc m seamX

theorem double_lower (hc : 0 ≤ c) (m n p : ℕ) :
    boxZ m c n p (Real.pi/2) 0 ^ 2 ≤ freeZ m c (twice n) p := by
  have h := cover_lower (grid_noloop n p) hc m seamX
  rw [cover_free,quarter_grid] at h
  exact h

theorem double_loss (hc : 0 ≤ c) (m n p : ℕ) (u v : ℝ) :
    freeZ m c (twice n) p - boxZ m c (twice n) p (2*u) v ≤
      freeZ m c n p ^ 2 - boxZ m c n p u v ^ 2 := by
  have h := cover_loss (grid_noloop n p) hc m seamX (tag_paired (angles u v)) (tag_norm _)
  rw [cover_free,cover_box,← freeZ_eq] at h
  exact h

def ratio (m : ℕ) (c : ℝ) (n p : ℕ) := freeZ m c (twice n) p / freeZ m c n p ^ 2

theorem ratio_pos (m : ℕ) (c : ℝ) (n p : ℕ) : 0 < ratio m c n p :=
  div_pos (freeZ_pos ..) (pow_pos (freeZ_pos ..) _)

theorem ratio_le (hc : 0 ≤ c) (m n p : ℕ) : ratio m c n p ≤ 1 :=
  (div_le_one (pow_pos (freeZ_pos ..) _)).mpr (double_upper hc m n p)

theorem ratio_lower (hc : 0 ≤ c) (m n p : ℕ) : (1 - dropX m c n p)^2 ≤ ratio m c n p := by
  rw [dropX,sub_sub_cancel,div_pow,ratio]
  exact div_le_div_of_nonneg_right (double_lower hc ..) (sq_nonneg _)

theorem ratio_loss (hc : 0 ≤ c) (m n p : ℕ) (u v : ℝ) :
    ratio m c n p * (1 - boxZ m c (twice n) p (2*u) v / freeZ m c (twice n) p) ≤
      1 - (boxZ m c n p u v / freeZ m c n p)^2 := by
  have h := div_le_div_of_nonneg_right (double_loss hc m n p u v) (sq_nonneg (freeZ m c n p))
  have he := freeZ_pos m c n p
  have hp := freeZ_pos m c (twice n) p
  rw [ratio,div_pow,mul_sub,mul_one,div_mul_div_comm, mul_comm (freeZ _ _ _ _),
    mul_div_mul_right _ _ hp.ne',← sub_div]
  simpa only [sub_div, div_self (pow_pos he 2).ne'] using h

theorem ratio_cross (hc : 0 ≤ c) (m n p : ℕ) :
    ratio m c n p * dropY m c (twice n) p ≤ 1 - (1 - dropY m c n p)^2 := by
  simpa only [dropY,sub_sub_cancel,mul_zero] using ratio_loss hc m n p 0 (Real.pi/2)

end QXY
