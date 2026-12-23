module

public import QXY.LocalOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A probe with compact support before correction and its separation from frozen heights. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}

variable {M : Ground n} {R S T : Rules} {U V : Device} {k : ℕ} {t : Chance}
variable {D : ℕ} {K E : ℝ}

structure Probe (c : Site n) (r h : ℕ) (f : Sheet) : Prop where
  legal : Usable n f
  loop : Lifted n 0 f
  one : f (pick c) = 1
  plateau : StillAt f c r
  far : ∀ x, h ≤ dist c (project n x) → f x = 0

theorem Probe.zero (hf : Probe c r h f) (hd : h+m ≤ dist c d) :
    StillAt f d m ∧ f (pick d) = 0 := by
  have ht (x) (hx : project n x = d) (y) (hy : sep x y ≤ m) : f y = 0 := by
    refine hf.far y ?_
    have := dist_tri c (project n y) d
    have he := dist_le (show project n y = _ from rfl) hx
    rw [sep_symm] at he
    omega
  exact ⟨fun x hx y hy => (ht x hx y hy).trans (ht x hx x (by rw [sep_self]; omega)).symm,
    ht _ (project_pick d) _ (by rw [sep_self]; omega)⟩

theorem Probe.satisfies (hf : Probe c r h f) (hd : h+m ≤ dist c d) :
    Admits (fun g => Pin g d m) f :=
  pin_admits (hf.zero hd).1 (hf.zero hd).2

theorem Probe.separation (hf : Probe c r h f) (hc : Control n D E K U)
    (hg : Usable n g) (hs : StillAt g c m) (hm : h+D ≤ m+1) (q : Bond n) :
    curl n (U g) q = 0 ∨ curl n (U f) q = 0 := by
  obtain ⟨X,hX,hq⟩ := hc.region q
  by_cases he : ∀ x ∈ X, f x = 0
  · exact .inr (hq _ hf.legal fun x hx y hy => (he x hx).trans (he y hy).symm)
  push Not at he
  obtain ⟨x,hx,ht⟩ := he
  have hl := lt_of_not_ge (mt (hf.far x) ht)
  obtain ⟨v,hv,hv'⟩ := dist_lift x c
  rw [dist_symm,sep_symm] at hv'
  have hu (y) (hy : y ∈ X) : g y = g v :=
    hs v hv y (by have := hX x hx y hy; have := sep_tri v x y; omega)
  exact .inl (hq _ hg fun x hx y hy => (hu x hx).trans (hu y hy).symm)

theorem Probe.split (hf : Probe c r h f) (hc : Control n D E K U)
    (hp : Pays M z t) (hl : 0 ≤ L) (hs : Slope f L) (hk : K*L ≤ z/16)
    (he : E*energy (curl n f) ≤ z) : Split M (curl n (U f)) t := by
  refine hp _ ?_ ((hc.cost hf.legal).trans he) fun q =>
    .inl ((near_cost (hc.slope hf.legal hl hs) (mul_nonneg hc.lip hl) (dual_ends q).1).trans hk)
  rw [flux_curl (hc.rise hf.legal hf.loop),Int.cast_zero]

def Loaded (M : Ground n) (U : Device) (R : Rules) (A : Finset (Site n))
    (r h : ℕ) (t : Chance) :=
  ∀ c ∈ A, ∃ f, Probe c r h f ∧ Admits R f ∧ Split M (curl n (U f)) t

end QXY.Rings
