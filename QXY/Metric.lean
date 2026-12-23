module

public import QXY.RayScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quotient distances on the integer cover with independent radius and distortion parameters. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

structure Scale where
  r : ℕ
  D : ℝ
  B : ℕ

structure Jump (i j : Scale) where
  d : ℕ
  pos : 0 < i.D
  inc : i.D ≤ j.D
  gap : i.D * (d + 1 : ℝ) ≤ j.D * ((d + 1 : ℝ) - (2*i.r+i.B))
  pad : 2*(i.r+i.B) ≤ j.B
  cover : i.r + d ≤ j.r

variable {n : ℕ} {i j : Scale}

structure Metric (n : ℕ) (i : Scale) where
  trip : Plane → Plane → ℕ → Prop
  direct : ∀ x y, trip x y (sep x y)
  chain : ∀ {x y z a b}, trip x y a → trip y z b → trip x z (a+b)
  move : ∀ {x y a v}, project n v = 0 → trip x y a → trip (x+v) (y+v) a
  bound : ∀ {x y a}, trip x y a → (sep x y:ℝ) ≤ i.D * (a:ℝ) + i.B

def first : Scale := ⟨1,1,0⟩

def ordinary (n : ℕ) : Metric n first where
  trip x y a := sep x y ≤ a
  direct _ _ := le_rfl
  chain := fun {x y z _ _} h k => (sep_tri x y z).trans (Nat.add_le_add h k)
  move := fun _ h => by rw [sep_add]; exact h
  bound := fun h => by simpa only [first,one_mul,Nat.cast_zero,add_zero] using
    (Nat.cast_le.mpr h : (_:ℝ) ≤ _)

def Club (i : Scale) (x y : Plane) := sep x y ≤ i.r

inductive Route (r : Metric n i) (A : Finset (Site n)) : Plane → Plane → ℕ → Prop
| bare {x y a} (trip : r.trip x y a) : Route r A x y a
| link {x y a u v c b} (trip : r.trip x u a) (hc : over A c)
    (hu : Club i c u) (hv : Club i c v) (next : Route r A v y b) :
    Route r A x y (a+b)

variable {r : Metric n i} {A : Finset (Site n)} {x y z : Plane} {a b : ℕ}

theorem Route.front (h : r.trip x y a) (k : Route r A y z b) : Route r A x z (a+b) := by
  cases k with
  | bare h₀ => exact .bare (r.chain h h₀)
  | link h₀ hc hu hv next =>
    rw [← add_assoc]
    exact .link (r.chain h h₀) hc hu hv next

theorem Route.chain (h : Route r A x y a) (k : Route r A y z b) : Route r A x z (a+b) := by
  induction h with
  | bare h => exact Route.front h k
  | link h hc hu hv _ ih =>
    rw [add_assoc]
    exact .link h hc hu hv (ih k)

theorem Route.move {p : Plane} (hp : project n p = 0) (h : Route r A x y a) :
    Route r A (x+p) (y+p) a := by
  induction h with
  | bare h => exact .bare (r.move hp h)
  | @link x y a u v c b h hc hu hv _ ih =>
    refine .link (c := c+p) (r.move hp h) ?_ ?_ ?_ ih
    · rw [over,map_add,hp,add_zero]; exact hc
    · rw [Club,sep_add]; exact hu
    rw [Club,sep_add]; exact hv

theorem Metric.here (r : Metric n i) (x : Plane) : r.trip x x 0 := by
  simpa only [sep_self] using r.direct x x

theorem Route.jump {c : Plane} (hc : over A c) (hx : Club i c x) (hy : Club i c y) :
    Route r A x y 0 := .link (r.here x) hc hx hy (.bare (r.here y))

end QXY.Rough
