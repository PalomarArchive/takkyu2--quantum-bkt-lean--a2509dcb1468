module

public import QXY.RayScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A periodic path relation, with simultaneous zero-cost jumps in separated disks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ}

def Estimate (j r t b : ℕ) := 2^j*r + t ≤ 2^j*(2*t + b)

theorem estimate_drop {r t b : ℕ} (h : Estimate j r t b) : r ≤ 2*t + b :=
  Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right ..) h) (by positivity : 0 < 2^j)

theorem estimate_add {r t b r' t' b' z : ℕ}
    (h : Estimate j r t b) (h' : Estimate j r' t' b') (hz : z ≤ r + r') :
    Estimate j z (t+t') (b+b') := by
  unfold Estimate at *
  have := Nat.mul_le_mul_left (2^j) hz
  simp only [Nat.mul_add] at *
  omega

structure Roads (n j : ℕ) where
  trip : Plane → Plane → ℕ → Prop
  direct : ∀ x y, trip x y (sep x y)
  chain : ∀ {x y z a b}, trip x y a → trip y z b → trip x z (a+b)
  move : ∀ {x y a v}, project n v = 0 → trip x y a → trip (x+v) (y+v) a
  bound : ∀ {x y a}, trip x y a → Estimate j (sep x y) a (radius j)

def streets (n : ℕ) : Roads n 0 where
  trip x y a := sep x y ≤ a
  direct _ _ := le_rfl
  chain := fun {x y z _ _} h k => (sep_tri x y z).trans (Nat.add_le_add h k)
  move := fun _ h => by rw [sep_add]; exact h
  bound := fun h => by unfold Estimate; simp only [pow_zero,one_mul]; omega

def Near (j : ℕ) (x y : Plane) := sep x y ≤ 4 * radius j

inductive Track (r : Roads n j) (A : Finset (Site n)) : Plane → Plane → ℕ → Prop
| bare {x y a} (trip : r.trip x y a) : Track r A x y a
| link {x y a u v c b} (trip : r.trip x u a) (hc : over A c)
    (hu : Near j c u) (hv : Near j c v) (next : Track r A v y b) :
    Track r A x y (a+b)

variable {r : Roads n j} {A : Finset (Site n)} {x y z : Plane} {a b : ℕ}

theorem Track.front (h : r.trip x y a) (k : Track r A y z b) : Track r A x z (a+b) := by
  cases k with
  | bare h₀ => exact .bare (r.chain h h₀)
  | link h₀ hc hu hv next =>
    rw [← add_assoc]
    exact .link (r.chain h h₀) hc hu hv next

theorem Track.chain (h : Track r A x y a) (k : Track r A y z b) : Track r A x z (a+b) := by
  induction h with
  | bare h => exact Track.front h k
  | link h hc hu hv _ ih =>
    rw [add_assoc]
    exact .link h hc hu hv (ih k)

theorem Track.move {p : Plane} (hp : project n p = 0) (h : Track r A x y a) :
    Track r A (x+p) (y+p) a := by
  induction h with
  | bare h => exact .bare (r.move hp h)
  | @link x y a u v c b h hc hu hv _ ih =>
    refine .link (c := c+p) (r.move hp h) ?_ ?_ ?_ ih
    · rw [over,map_add,hp,add_zero]; exact hc
    · rw [Near,sep_add]; exact hu
    rw [Near,sep_add]; exact hv

theorem Roads.here (r : Roads n j) (x : Plane) : r.trip x x 0 := by
  simpa only [sep_self] using r.direct x x

theorem Track.jump {c : Plane} (hc : over A c) (hx : Near j c x) (hy : Near j c y) :
    Track r A x y 0 := .link (r.here x) hc hx hy (.bare (r.here y))

theorem estimate_pad {w q t : ℕ} (h : Estimate j w t (radius j)) (hz : q ≤ w + 4*radius j) :
    Estimate (j+1) q t (5*radius j) := by
  have h' := Nat.mul_le_mul_left (2^j) hz
  unfold Estimate at *
  rw [pow_succ]
  simp only [Nat.mul_add] at *
  nlinarith

end QXY.Ray
