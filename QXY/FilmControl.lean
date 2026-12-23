module

public import QXY.FilmEdge
public import QXY.FilmTilt
public import QXY.FilmNodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform exponential moment bounds on the entire real line for both angular scales. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

namespace Tilt

theorem locate (hx : 0 ≤ x) (hu : x < 16) :
    ∃ j < 128, ∃ v : ℝ, |v| ≤ 1 ∧ x = center j + v/16 := by
  let j := ⌊8*x⌋₊
  have hl : (j:ℝ) ≤ 8*x := Nat.floor_le (by positivity)
  have hh : 8*x < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < 128 := by exact_mod_cast (show (j:ℝ)<128 by linarith)
  refine ⟨j,hj,16*x-(2*j+1:ℝ),abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  unfold center; push_cast; ring

variable (T : Tilt)

theorem accurate (ha : Good A) (h₁ : T.edgeOK (twins A) = true)
    (h₂ : Cascade.scan (T.test (twins A)) 128 = true) :
    canvas (twins A) T.plus |x| ≤ canvas (twins A) T.minus |x| := by
  rcases lt_or_ge |x| 16 with hx|hx
  · obtain ⟨j,hj,v,hv,he⟩ := locate (abs_nonneg x) hx
    rw [he]
    exact Pass.inside ha.paired T.plus_nn T.minus_nn (T.passed (Cascade.scan_spec h₂ hj)) hv
  exact T.edge h₁ hx

theorem controls (ha : Good A) (hc : T.cost ≤ 1000) (hp : 0 < T.angle)
    (h₁ : T.edgeOK (twins A) = true) (h₂ : Cascade.scan (T.test (twins A)) 128 = true) :
    ha.paired.film.Controls T.H T.rate := by
  refine all_tilts (by unfold H; positivity) fun x => ?_
  have h := T.converted ha.paired hc (T.accurate (x:=x) ha h₁ h₂)
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx] at h
  have he : ha.paired.film.moment (-x) T.H = ha.paired.film.moment x T.H :=
    twin_even A (fun d => exp (T.H^2*d)) x
  rwa [abs_of_nonpos hx,he,ha.symmetric] at h

end Tilt

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem short_control : mural.Controls (207/100) (159/1000) :=
  shortTilt.controls dots_good (by decide) (by decide) (by decide +kernel) testShort

theorem long_control : mural.Controls (296/100) (180/1000) :=
  longTilt.controls dots_good (by decide) (by decide) (by decide +kernel) testLong

theorem mural_bounded : mural.Bounded (58/100) := dots_good.paired.film_bounded

end QXY.Mosaic
