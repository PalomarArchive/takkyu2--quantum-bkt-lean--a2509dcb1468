module

public import QXY.HeightProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum by parts to exploit a subsolution of the one-dimensional tridiagonal system. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y : Plane} {z a b L : ℝ} {i j : ℕ} {v : ℕ → ℝ}

theorem rails_cost (hr : r ≤ m) (hh : m < h) :
    series (radial (m+1)) (contour r h v) ≤
    8*(spacing m + coefR m*(v (m+1) - v m)^2) := by
  have ha : spacing m = (m+1/2:ℝ)*(spacing m)^2 := by
    unfold spacing
    field_simp
  refine le_trans ?_ (le_of_eq ((radial_cost_total m (spacing m) (v (m+1)-v m)).trans ?_))
  · refine count_sides (rails m) ?_
    intro a j hj
    have ht : (slot m j).natAbs ≤ m := by unfold slot; omega
    dsimp only [rail]
    rw [← Nat.cast_add_one,height_spin a (ht.trans (Nat.le_succ m)),height_spin a ht,
      height_diff hr hh]
  rw [← ha]

theorem flanks_cost :
    series (rim m) (contour r h v) ≤ 8*(coefT m*(v m)^2) := by
  refine le_trans ?_ (tang_cost_total m (v m)).le
  refine count_sides (flanks m) ?_
  intro a j hj
  have ht : (slot m j).natAbs ≤ m := by unfold slot; omega
  have hs : (slot m j + 1).natAbs ≤ m := by unfold slot; omega
  dsimp only [sideEdge]
  rw [height_spin a ht,height_spin a hs,heightAt,heightAt]
  push_cast
  ring

def transfer (v : ℕ → ℝ) (m : ℕ) :=
  coefT m * (v m)^2 + v m * (coefR (m-1:ℝ)*(v m - v (m-1)))

def Adequate (r h : ℕ) (v : ℕ → ℝ) :=
  ∀ m, r ≤ m → m < h → 0 < v m →
    coefT m * v m + coefR (m-1:ℝ)*(v m - v (m-1)) - coefR m*(v (m+1) - v m) ≤ 2/3*m

theorem Adequate.step (hv : Adequate r h v) (hp : Profile r h v)
    (hr : r ≤ m) (hh : m < h) :
    transfer v m + (spacing m + coefR m*(v (m+1) - v m)^2) + coefT (m+1) * (v (m+1))^2 ≤
      credit v m + transfer v (m+1) := by
  simp only [transfer,credit,Nat.cast_add_one,add_sub_cancel_right,Nat.add_sub_cancel]
  rcases (hp.nonneg m).eq_or_lt with he|he
  · rw [← he]
    apply le_of_eq
    ring
  linarith only [mul_le_mul_of_nonneg_right (hv m hr hh he) he.le]

theorem Profile.cumulative (hp : Profile r h v) (hv : Adequate r h v)
    (hr : r ≤ m) (hh : m ≤ h) :
    series (edges m) (contour r h v) ≤ 8*(spanSum r m v + transfer v m) := by
  induction m,hr using Nat.le_induction with
  | base =>
    have hs : series (edges r) (contour r h v) = 0 := by
      refine sum_eq_zero fun e he => ?_
      obtain ⟨ha,hb⟩ := in_edges.mp he
      simp [hp.zero hb,hp.zero (ha.lower.trans hb)]
    simp [hs,spanSum,transfer,hp.inner r le_rfl]
  | succ m hr ih =>
    rw [split_square (Nat.succ_pos _),Nat.succ_sub_one,spanSum,sum_Ico_succ_top hr]
    have ht := ih (Nat.le_of_succ_le hh)
    unfold spanSum at ht
    have hf := flanks_cost (m:=m+1) (v:=v) (r:=r) (h:=h)
    rw [Nat.cast_add_one] at hf
    linarith only [ht,hf,rails_cost (v:=v) hr hh,hv.step hp hr hh]

theorem Profile.cost (hp : Profile r h v) (hv : Adequate r h v) :
    series (edges h) (contour r h v) ≤ 8*spanSum r h v := by
  simpa [transfer,hp.outer h le_rfl] using hp.cumulative hv hp.room.le le_rfl

end QXY.Rings
