module

public import QXY.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite-denominator plateau on the torus with uniform energy cost. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ} {r : Roads n j} {x y : Plane} {t : ℕ}

theorem cost_exists (r : Roads n j) (c : Site n) (x : Plane) :
    ∃ t, ∃ y, project n y = c ∧ r.trip x y t :=
  ⟨_,pick c,project_pick _,r.direct ..⟩

def cost (r : Roads n j) (c : Site n) (x : Plane) := Nat.find (cost_exists r c x)

theorem cost_le (h : r.trip x y t) (c : Site n) : cost r c x ≤ t + cost r c y := by
  obtain ⟨z,hz,ht⟩ := Nat.find_spec (cost_exists r c y)
  exact Nat.find_min' (cost_exists r c x) ⟨_,hz,r.chain h ht⟩

theorem cost_move_le (r : Roads n j) (c : Site n) (x : Plane) {v : Plane}
    (hv : project n v = 0) : cost r c (x+v) ≤ cost r c x := by
  obtain ⟨z,hz,ht⟩ := Nat.find_spec (cost_exists r c x)
  exact Nat.find_min' (cost_exists r c (x+v))
    ⟨_,by rw [map_add,hz,hv,add_zero],r.move hv ht⟩

theorem cost_move (r : Roads n j) (c : Site n) (x : Plane) {v : Plane}
    (hv : project n v = 0) : cost r c (x+v) = cost r c x := by
  apply le_antisymm (cost_move_le r c x hv)
  have hh := cost_move_le r c (x+v) (show project n (-v) = 0 by rw [map_neg,hv,neg_zero])
  rwa [add_neg_cancel_right] at hh

def tent (r : Roads n j) (c : Site n) (x : Plane) :=
  min (radius j) (8 * radius j - cost r c x)

def wave (r : Roads n j) (c : Site n) (x : Plane) : ℝ :=
  (tent r c x : ℝ) / (radius j:ℝ)

theorem wave_flat (r : Roads n j) (c : Site n) : Flat r (wave r c) := by
  intro x y h k
  have h₁ := cost_le h c
  have h₂ := cost_le k c
  unfold wave tent
  rw [show cost r c x = cost r c y by omega]

theorem wave_grid (r : Roads n j) (c : Site n) : Grid (radius j) (wave r c) := by
  intro x
  exact ⟨(tent r c x : ℤ), by rw [wave, Int.cast_natCast]⟩

theorem wave_lifted (r : Roads n j) (c : Site n) : Lifted n 0 (wave r c) := by
  intro x u hu
  simp only [wave,tent,cost_move r c x hu,Int.cast_zero,zero_mul,zero_div,add_zero]

theorem wave_step (r : Roads n j) (c : Site n) (x y : Plane) (h : sep x y ≤ 1) :
    |wave r c x - wave r c y| ≤ 1/(radius j:ℝ) := by
  have h₁ := cost_le (r.direct x y) c
  have h₂ := cost_le (r.direct y x) c
  rw [sep_symm] at h₂
  rw [wave,wave,← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (radius j:ℝ) by positivity)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have he : |(tent r c x:ℤ) - (tent r c y:ℤ)| ≤ 1 := by unfold tent; rw [abs_le]; constructor <;> omega
  exact_mod_cast he

theorem wave_one (r : Roads n j) (c : Site n) (h : dist c (project n x) ≤ 4*radius j) :
    wave r c x = 1 := by
  obtain ⟨v,hv,he⟩ := dist_lift x c
  have ht : cost r c x ≤ sep x v :=
    Nat.find_min' (cost_exists r c x) ⟨v,hv,r.direct ..⟩
  rw [dist_symm] at h
  rw [wave, show tent r c x = radius j by unfold tent; omega]
  exact div_self (by exact_mod_cast (radius_pos j).ne')

theorem wave_zero (r : Roads n j) (c : Site n) (h : 17*radius j ≤ dist c (project n x)) :
    wave r c x = 0 := by
  obtain ⟨v,hv,he⟩ := Nat.find_spec (cost_exists r c x)
  have hd := dist_le hv (show project n x = _ from rfl)
  rw [sep_symm] at hd
  have ht : sep x v ≤ 2*cost r c x + radius j := estimate_drop (r.bound he)
  rw [wave,show tent r c x = 0 by unfold tent; omega,Nat.cast_zero,zero_div]

end QXY.Ray
