module

public import QXY.Shortcut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Center-to-center hops pay for the loss at a new scale, including repeated visits. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ} {r : Roads n j} {A : Finset (Site n)} {x y z : Plane} {a b : ℕ}

theorem estimate_far {w q t : ℕ} (h : Estimate j w t (radius j))
    (hz : q ≤ w + 8*radius j) (hd : horizon j < 2*q) :
    Estimate (j+1) q t 0 := by
  have hr := estimate_drop h
  have hr' := margin j
  rw [horizon_scale] at hd hr'
  have hcost : 18*(2^j*radius j) ≤ t := by omega
  have h' := Nat.mul_le_mul_left (2^j) hz
  unfold Estimate at *
  rw [pow_succ]
  nlinarith

theorem estimate_blank {t : ℕ} : Estimate j 0 t 0 := by
  have hp : t ≤ 2^j*t := Nat.le_mul_of_pos_left _ (by positivity)
  unfold Estimate
  nlinarith

theorem center_hop (hh : huge n j) (h : Spread j A)
    {c d : Plane} (hc : over A c) (hd : over A d)
    (hx : Near j c x) (hy : Near j d y) (ha : r.trip x y a) :
    Estimate (j+1) (sep c d) a 0 := by
  by_cases he : c = d
  · rw [he,sep_self]
    exact estimate_blank
  refine estimate_far (r.bound ha) ?_ (spread_lift hh h hc hd he)
  have h₁ := sep_tri c x d
  have h₂ := sep_tri x y d
  unfold Near at *
  rw [sep_symm d] at hy
  omega

theorem Track.center (hh : huge n j) (h : Spread j A) (ht : Track r A x y a)
    {c : Plane} (hc : over A c) (hx : Near j c x) :
    Estimate (j+1) (sep c y) a (5*radius j) := by
  induction ht generalizing c with
  | @bare x y a hxy =>
    apply estimate_pad (r.bound hxy)
    have := sep_tri c x y
    unfold Near at hx
    omega
  | @link x y a u v d b ht hd hu hv _ ih =>
    simpa only [zero_add] using estimate_add (center_hop hh h hc hd hx hu ht)
      (ih hd hv) (sep_tri c d y)

theorem Track.bound (hh : huge n j) (h : Spread j A) (ht : Track r A x y a) :
    Estimate (j+1) (sep x y) a (radius (j+1)) := by
  have hw : ∀ t u, Estimate (j+1) t u (5*radius j) →
      Estimate (j+1) t u (radius (j+1)) := by
    intro t u hu
    unfold Estimate at *
    rw [radius_succ]
    exact hu.trans (Nat.mul_le_mul_left _ (by omega))
  cases ht with
  | bare hxy => exact hw _ _ (estimate_pad (r.bound hxy) (Nat.le_add_right ..))
  | @link x y a u v d b ht hd hu hv k =>
    have e : sep x d ≤ sep x u + 4*radius j := by
      rw [Near,sep_symm] at hu
      exact (sep_tri x u d).trans (Nat.add_le_add_left hu _)
    have hk := estimate_add (estimate_pad (r.bound ht) e) (k.center hh h hd hv) (sep_tri x d y)
    unfold Estimate at *
    rw [radius_succ]
    exact hk.trans (Nat.mul_le_mul_left _ (by omega))

def close (r : Roads n j) (hh : huge n j) (h : Spread j A) : Roads n (j+1) where
  trip := Track r A
  direct x y := .bare (r.direct x y)
  chain := Track.chain
  move := Track.move
  bound := Track.bound hh h

def Flat (r : Roads n j) (f : Plane → ℝ) := ∀ x y, r.trip x y 0 → r.trip y x 0 → f x = f y

def Still (f : Plane → ℝ) (x : Plane) (d : ℕ) := ∀ y, sep x y ≤ d → f y = f x

theorem Flat.old {f : Plane → ℝ} {hh : huge n j} {h : Spread j A}
    (hf : Flat (close r hh h) f) : Flat r f :=
  fun _ _ hxy hyx => hf _ _ (.bare hxy) (.bare hyx)

theorem Flat.near {f : Plane → ℝ} {hh : huge n j} {h : Spread j A}
    (hf : Flat (close r hh h) f) (hx : over A x) :
    Still f x (4 * radius j) := by
  intro y hy
  exact hf _ _ (Track.jump hx hy (by rw [Near,sep_self]; omega))
    (Track.jump hx (by rw [Near,sep_self]; omega) hy)

end QXY.Ray
