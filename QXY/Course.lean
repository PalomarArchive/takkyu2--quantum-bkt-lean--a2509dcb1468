module

public import QXY.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local check for each stage using a dyadic number of permitted failures. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

abbrev Course (n : ℕ) (i : Scale) (p : ℝ) := Guarantee 1 (PrismClass n) payoff p i

variable {n k l b W : ℕ} {i j : Scale} {p p' H : ℝ}

theorem energy_pos (k : ℕ) : 0 < limitEnergy k := by unfold limitEnergy; positivity

theorem course_step (w : Jump i j) (hh : w.d < side n) (hi : 1 ≤ i.r)
    (hr : i.r-1 ≤ b) (hd : b+b ≤ w.d+1)
    (hw : 2 ≤ W) (hH : 1 ≤ H) (hl : 12 ≤ l)
    (hb : Budget i i.r W H) (hk : 0 < k)
    (hs : i.D*((stop k i.r W:ℝ)-1)+i.B+1 < b)
    (he : (3*(k:ℝ)+1)*(4*H^2) ≤ limitEnergy l * (k:ℝ)^2)
    (hp : 0 ≤ p) (hq : ((ticket l).prob+((2*w.d+1:ℝ)^2)*p)*p ≤ p')
    (h : Course n j p') : Course n i p := by
  let y : Layer := ⟨i.r-1,w.d,b,limitEnergy l,ticket l,hr,hd⟩
  exact previous w hh y rfl hi rfl hp hq (corner_test y rfl hi hw hH hb hk hs he)
    (prism_pays hl) h

theorem course_head (w : Jump i j) (hh : w.d < side n) (hi : i.r = 2) (hb : i.B = 0)
    (hw : 2 ≤ W) (hl : 12 ≤ l) (hd : (W+1)+(W+1) ≤ w.d+1)
    (he : 4*(W:ℝ)^2 + 8*W ≤ limitEnergy l * (W:ℝ)^2)
    (hp : 0 ≤ p) (hq : ((ticket l).prob+((2*w.d+1:ℝ)^2)*p)*p ≤ p')
    (h : Course n j p') : Course n i p := by
  let y : Layer := ⟨1,w.d,W+1,limitEnergy l,ticket l,by omega,hd⟩
  exact previous w hh y rfl (by omega) (by change 1 = i.r-1; omega) hp hq
    (flatcap_test hi hb hw y rfl le_rfl he) (prism_pays hl) h

end QXY.Rough
