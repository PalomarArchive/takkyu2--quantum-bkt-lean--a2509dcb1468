module

public import QXY.Cofinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cofinal version of the transfer rule, convenient for checking the preliminary scales. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

def Often (i : Scale) (p : ℝ) :=
  ∀ N : ℕ, ∃ n ≥ N, Even (side n) ∧ Course n i p

structure Link (i j : Scale) (d : ℕ) : Prop where
  pos : 0 < i.D
  inc : i.D ≤ j.D
  gap : i.D * (d + 1 : ℝ) ≤ j.D * ((d + 1 : ℝ) - (2*i.r+i.B))
  pad : 2*(i.r+i.B) ≤ j.B
  cover : i.r + d ≤ j.r

variable {i j : Scale} {p p' : ℝ} {d : ℕ}

def Link.jump (h : Link i j d) : Jump i j :=
  ⟨d,h.pos,h.inc,h.gap,h.pad,h.cover⟩

theorem Often.of_stable {k : ℕ} (h : Stable k i) (hp : 0 ≤ p) (hp' : p ≤ target k i) :
    Often i p := by
  intro N
  obtain ⟨n,hn,he,hc⟩ := Stable.boxes (N+4) h
  exact ⟨n,by unfold side at hn; omega,he,hc.lower hp hp'⟩

theorem Often.pull (d : ℕ) (h : Often j p')
    (hc : ∀ n, d < side n → Course n j p' → Course n i p) : Often i p := by
  intro N
  obtain ⟨n,hn,he,h'⟩ := h (N+d)
  exact ⟨n,by omega,he,hc n (by unfold side; omega) h'⟩

theorem Often.step (h : Often j p') (d b W k l : ℕ)
    (w : Link i j d) (hi : 1 ≤ i.r) (hr : i.r-1 ≤ b) (hd : b+b ≤ d+1)
    (hw : 2 ≤ W) (hH : 1 ≤ i.D) (hl : 12 ≤ l) (hk : 0 < k)
    (hb : i.D*((i.r:ℝ)-1)+i.B+3/2 ≤ i.D*W)
    (hs : i.D*((stop k i.r W:ℝ)-1)+i.B+1 < b)
    (he : (3*(k:ℝ)+1)*(4*i.D^2) ≤ limitEnergy l * (k:ℝ)^2)
    (hp : 0 ≤ p) (hq : ((ticket l).prob+((2*d+1:ℝ)^2)*p)*p ≤ p') :
    Often i p :=
  h.pull d fun _ hh => course_step w.jump hh hi hr hd hw hH hl ⟨by omega,w.pos,le_rfl,hb⟩ hk hs he hp hq

theorem Often.head (h : Often j p') (d W l : ℕ)
    (w : Link i j d) (hi : i.r = 2) (hb : i.B = 0) (hw : 2 ≤ W) (hl : 12 ≤ l)
    (hd : W+1+(W+1) ≤ d+1)
    (he : 4*(W:ℝ)^2 + 8*W ≤ limitEnergy l * (W:ℝ)^2)
    (hp : 0 ≤ p) (hq : ((ticket l).prob+((2*d+1:ℝ)^2)*p)*p ≤ p') :
    Often i p :=
  h.pull d fun _ hh => course_head w.jump hh hi hb hw hl hd he hp hq

end QXY.Rough
