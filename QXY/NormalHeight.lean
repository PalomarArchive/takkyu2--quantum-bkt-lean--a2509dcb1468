module

public import QXY.ProfileSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the trial so that the inner square is at height one. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y : Plane} {z a b L : ℝ} {i j : ℕ} {v : ℕ → ℝ}

theorem Smooth.nonneg (hs : Smooth r h v L) (hv : Profile r h v) : 0 ≤ L := by
  refine le_trans ?_ (hs _ le_rfl hv.room)
  exact add_nonneg (add_nonneg (by unfold spacing; positivity)
    (mul_nonneg (abs_nonneg _) (excursion_nn _))) (mul_nonneg (by positivity) (hv.nonneg _))

theorem Smooth.near (hs : Smooth r h v L) (hv : Profile r h v) (he : sep x y ≤ 1)
    (hxy : lev y ≤ lev x) : |contour r h v x - contour r h v y| ≤ L := by
  have ha := lev_lip he
  have h₁ := ord_lip he
  have h₂ := ord_lip (x:=y) (y:=x) (by rwa [sep_symm])
  rcases le_or_gt (lev x) r with hx|hx
  · rw [hv.zero hx,hv.zero (hxy.trans hx),sub_self,abs_zero]
    exact hs.nonneg hv
  rcases le_or_gt h (lev y) with hy|hy
  · rw [hv.full hy,hv.full (hy.trans hxy),sub_self,abs_zero]
    exact hs.nonneg hv
  have hi := ord_le x
  rw [contour,contour]
  rcases hxy.eq_or_lt with hh|hh
  · rw [hh] at hy ⊢
    exact hs.side hv hx hy.le hi ((ord_le _).trans hxy) h₁ h₂
  rw [show lev x = lev y+1 by omega] at hi ⊢
  exact height_change hv hs (by omega) hy hi (ord_le _) h₁ h₂

def raised (r h : ℕ) (v : ℕ → ℝ) (x : Plane) :=
  1-contour r h v x / spanSum r h v

theorem Smooth.sketch (hs : Smooth r h v L) (hv : Profile r h v) :
    Sketch r h (L / spanSum r h v) (raised r h v) := by
  refine ⟨hv.room.le,fun x => ration_one.sub ((hv.rat _).div
    (ration_total (fun j _ => hv.credit_rat j))),div_nonneg (hs.nonneg hv) hv.pos.le,?_,?_,?_⟩
  · intro x y hxy
    rw [raised,raised,sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hv.pos]
    refine div_le_div_of_nonneg_right ?_ hv.pos.le
    rcases le_total (lev x) (lev y) with h|h
    · exact hs.near hv (by rwa [sep_symm]) h
    rw [abs_sub_comm]
    exact hs.near hv hxy h
  · intro x hx
    simp [raised,hv.zero hx]
  intro x hx
  rw [raised,hv.full hx,div_self hv.pos.ne',sub_self]

theorem Profile.normal (hv : Profile r h v) (ha : Adequate r h v) :
    series (edges h) (raised r h v) ≤ 8 / spanSum r h v := by
  have he : series (edges h) (raised r h v) =
      series (edges h) (contour r h v) / spanSum r h v ^2 := by
    rw [series,series,sum_div]
    refine sum_congr rfl fun e _ => ?_
    rw [raised,raised,sub_sub_sub_cancel_left,← sub_div,div_pow,sub_sq_comm]
  rw [he]
  have := hv.pos
  exact (div_le_div_of_nonneg_right (hv.cost ha) (sq_nonneg _)).trans_eq (by field_simp)

end QXY.Rings
