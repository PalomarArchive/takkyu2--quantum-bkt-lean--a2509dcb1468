module

public import QXY.Metric
public import QXY.Roads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scale update for the quotient distance under simultaneous jumps in separated squares. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n : ℕ} {i j : Scale} (w : Jump i j)
  {r : Metric n i} {A : Finset (Site n)} {x y z : Plane} {a b : ℕ}

def Apart (d : ℕ) (A : Finset (Site n)) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → d < dist x y

include w in
theorem left_pad (ha : r.trip x y a) (he : sep z x ≤ i.r) :
    (sep z y:ℝ) ≤ j.D * a + ((i.r:ℝ)+i.B) := by
  have ht : (sep z y:ℝ) ≤ sep z x + (sep x y:ℝ) := by exact_mod_cast sep_tri z x y
  linarith [r.bound ha,show (sep z x:ℝ) ≤ i.r by exact_mod_cast he,
    mul_le_mul_of_nonneg_right w.inc (Nat.cast_nonneg a)]

theorem hop (hh : w.d < side n) (h : Apart w.d A)
    {c d : Plane} (hc : over A c) (hd : over A d)
    (hx : Club i c x) (hy : Club i d y) (ha : r.trip x y a) :
    (sep c d:ℝ) ≤ j.D * a := by
  have hp := w.pos
  have hq := w.inc
  by_cases he : c = d
  · rw [he,sep_self,Nat.cast_zero]
    exact mul_nonneg (hp.le.trans hq) (Nat.cast_nonneg _)
  have hs : w.d+1 ≤ sep c d := by
    by_cases hm : project n c = project n d
    · exact hh.trans_le (wrap_size hm he)
    exact (h _ hc _ hd hm).trans_le (dist_le rfl rfl)
  have hu : sep c d ≤ sep x y + 2*i.r := by
    have h₁ := sep_tri c x d
    have h₂ := sep_tri x y d
    unfold Club at *
    rw [sep_symm d] at hy
    omega
  have hl : (w.d:ℝ)+1 ≤ sep c d := by exact_mod_cast hs
  have hk : (sep c d:ℝ) ≤ sep x y + 2*(i.r:ℝ) := by exact_mod_cast hu
  apply le_of_mul_le_mul_left _ hp
  have h₀ : (sep c d:ℝ) - (2*i.r+i.B) ≤ i.D*a := by linarith [r.bound ha]
  linarith [mul_le_mul_of_nonneg_left h₀ (hp.le.trans hq),
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq),w.gap]

theorem Route.center (hh : w.d < side n) (h : Apart w.d A) (ht : Route r A x y a)
    {c : Plane} (hc : over A c) (hx : Club i c x) :
    (sep c y:ℝ) ≤ j.D * a + ((i.r:ℝ)+i.B) := by
  induction ht generalizing c with
  | @bare x y a hxy => exact left_pad w hxy hx
  | @link x y a u v d b ht hd hu hv _ ih =>
    have he : (sep c y:ℝ) ≤ sep c d + (sep d y:ℝ) := by exact_mod_cast sep_tri c d y
    rw [Nat.cast_add]
    linarith [hop w hh h hc hd hx hu ht,ih hd hv]

theorem Route.bound (hh : w.d < side n) (h : Apart w.d A) (ht : Route r A x y a) :
    (sep x y:ℝ) ≤ j.D * a + (j.B:ℝ) := by
  have hp : 2*((i.r:ℝ)+i.B) ≤ j.B := by exact_mod_cast w.pad
  cases ht with
  | bare hxy =>
    linarith [left_pad w hxy (show sep x x ≤ i.r by rw [sep_self]; omega),
      Nat.cast_nonneg (α := ℝ) i.r, Nat.cast_nonneg (α := ℝ) i.B]
  | @link x y a u v d b ht hd hu hv k =>
    have e : sep x d ≤ sep x u + i.r := by
      rw [Club,sep_symm] at hu
      exact (sep_tri x u d).trans (Nat.add_le_add_left hu _)
    have hx : (sep x d:ℝ) ≤ sep x u + (i.r:ℝ) := by exact_mod_cast e
    have he : (sep x y:ℝ) ≤ sep x d + (sep d y:ℝ) := by exact_mod_cast sep_tri x d y
    rw [Nat.cast_add]
    linarith [r.bound ht,mul_le_mul_of_nonneg_right w.inc (Nat.cast_nonneg a),k.center w hh h hd hv]

def shorten (r : Metric n i) (hh : w.d < side n) (h : Apart w.d A) : Metric n j where
  trip := Route r A
  direct x y := .bare (r.direct x y)
  chain := Route.chain
  move := Route.move
  bound := Route.bound w hh h

def Level (r : Metric n i) (f : Plane → ℝ) := ∀ x y, r.trip x y 0 → r.trip y x 0 → f x = f y

theorem Level.old {f : Plane → ℝ} {hh : w.d < side n} {h : Apart w.d A}
    (hf : Level (shorten w r hh h) f) : Level r f :=
  fun _ _ hxy hyx => hf _ _ (.bare hxy) (.bare hyx)

theorem Level.near {f : Plane → ℝ} {hh : w.d < side n} {h : Apart w.d A}
    (hf : Level (shorten w r hh h) f) (hx : over A x) : Still f x i.r := by
  intro y hy
  exact hf _ _ (Route.jump hx hy (by rw [Club,sep_self]; omega))
    (Route.jump hx (by rw [Club,sep_self]; omega) hy)

theorem level_sub {f g : Plane → ℝ} (h : Level r g) (k : Level r f) (u : ℝ) :
    Level r (g-u • f) := by
  intro x y h₁ h₂
  simp only [Pi.sub_apply,Pi.smul_apply,h _ _ h₁ h₂,k _ _ h₁ h₂]

end QXY.Rough
