module

public import QXY.PeakSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Height, support, denominator and energy of an affine profile on dyadic annuli. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n b A W k : ℕ} {i : Scale} {H : ℝ}

theorem cone_lift (s : Metric n i) (c : Site n) (A W k : ℕ) :
    Lifted n 0 (cone s c A W k) := by
  intro x v hv
  simp only [cone,rangeTo_move s c x hv,Int.cast_zero,zero_mul,zero_div,add_zero]

theorem cone_grid (s : Metric n i) (c : Site n) (A k : ℕ) (hw : 0 < W) :
    Grid (2^k*W) (cone s c A W k) := by
  intro x
  obtain ⟨l,h⟩ := peak_grid k A (rangeTo s c x) hw
  exact ⟨l,by simpa only [cone,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h⟩

theorem cone_top (s : Metric n i) (c : Site n) (k : ℕ) (hw : 0 < W) {x : Plane}
    (hx : dist c (project n x) ≤ A) : cone s c A W k x = k :=
  peak_full _ hw ((rangeTo_short s c x).trans hx)

theorem cone_base (s : Metric n i) (c : Site n) (hp : 0 < i.D)
    (hb : i.D*((stop k A W:ℝ)-1)+i.B < b) {x : Plane} (hx : b ≤ dist c (project n x)) :
    cone s c A W k x = 0 := by
  apply peak_zero
  by_contra! he
  have ht : (rangeTo s c x:ℝ)+1 ≤ stop k A W := by exact_mod_cast he
  linarith [mul_le_mul_of_nonneg_left ht hp.le,rangeTo_bound s c x,
    show (b:ℝ) ≤ dist c (project n x) by exact_mod_cast hx]

theorem cone_energy (h : Budget i A W H) (s : Metric n i) (c : Site n) (k : ℕ) :
    energy (curl n (cone s c A W k)) ≤ 2*((3*(k:ℝ)+1)*(4*H^2)) := by
  have he (a : Bool) : ∑ x : Site n, (curl n (cone s c A W k) (x,a))^2 ≤
      (3*(k:ℝ)+1)*(4*H^2) :=
    cone_sum h s c k (fun x => left (x,a)) (fun x => right (x,a))
      (fun x => (dual_ends (x,a)).2.1) (fun x => (dual_ends (x,a)).2.2) (fun x => (dual_ends (x,a)).1)
  rw [energy,Fintype.sum_prod_type_right,Fintype.sum_bool,two_mul]
  exact add_le_add (he _) (he _)

end QXY.Rough
