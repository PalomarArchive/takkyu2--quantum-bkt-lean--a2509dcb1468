module

public import QXY.FilmControl
public import QXY.PrismTerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the first two square corrections by exact comparisons against rational exponentials. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Rough QXY.Cluster
variable {E : ℝ} {M : Ground n}

theorem exp_upper (a b c d : ℕ) (hb : 0 < b) (hd : 0 < d) (hx : x ≤ -(a:ℝ)/b)
    (ht : (Window.negExp a b).hi*d ≤ c*unit) : exp x ≤ c/(d:ℝ) := by
  apply (exp_le_exp.mpr hx).trans
  refine (Window.negExp_holds a hb).2.trans ?_
  rw [read,div_le_div_iff₀ unit_pos (by positivity)]
  exact_mod_cast ht

def launch : Chance := ⟨20/1000000,by norm_num,by norm_num⟩
def value := exp (-18*(58/100))
def Design (n : ℕ) (M : Ground n) := ∃ r, M = mural.system n r

theorem close_recoil (hp : 0 < E) (he : E ≤ 120/17) :
    recoil (58/100*E) ≤ 1/10 := by
  rw [recoil]
  rw [← Nat.cast_one (R:=ℝ)]
  refine exp_upper 235 100 1 10 (by decide) (by decide) ?_ (by decide +kernel)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [pi_gt_d2]

theorem start_recoil : recoil (58/100*4) ≤ 3/200 := by
  rw [recoil]
  change _ ≤ (↑(3:ℕ):ℝ)/↑(200:ℕ)
  refine exp_upper 421 100 3 200 (by decide) (by decide) ?_ (by decide +kernel)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [pi_gt_d2]

theorem launch_cost :
    2*(21/10)*exp (-2*π*(296/100)+(296/100)^2*(180/1000)*4) ≤ launch.prob := by
  have hx := exp_upper 1227 100 47 10000000 (by decide) (by decide)
    (x:=-2*π*(296/100)+(296/100)^2*(180/1000)*4)
    (by push_cast; linarith [pi_gt_d2]) (by decide +kernel)
  change _ ≤ 20/1000000
  push_cast at hx
  linarith

theorem starter_cost :
    2*3*exp (-2*π*(26/10)+(26/10)^2*(159/1000)*(120/17)) ≤ firstChance.prob := by
  have hx := exp_upper 85 10 22 100000 (by decide) (by decide)
    (x:=-2*π*(26/10)+(26/10)^2*(159/1000)*(120/17))
    (by push_cast; linarith [pi_gt_d2]) (by decide +kernel)
  change _ ≤ 1/700
  push_cast at hx
  linarith

end QXY.Mosaic
