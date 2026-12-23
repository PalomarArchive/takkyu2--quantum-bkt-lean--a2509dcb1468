module

public import QXY.LogRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend the small narrow-component fraction to every point of a unit interval. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Rough Real
variable {l f g : List Node} {x y z t u p s w : ℝ}

def Live (l : List Node) := ∀ x, 0 < rays l x

theorem log_bell (hf : Live f) (s x : ℝ) :
    Real.log (bellSum f s x) = Real.log (rays f x) - s*x^2 := by
  rw [bellSum,Real.log_mul (hf _).ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

def Share (f g : List Node) (s w p x : ℝ) :=
  bellSum g w x ≤ p * bellSum f s x

variable (hf : Live f) (hg : Live g) (hp : 0 < p)

include hf hg hp in
theorem share_iff :
    Share f g s w p x ↔
      Real.log (rays g x) ≤ Real.log p + Real.log (rays f x) + (w-s)*x^2 := by
  have h₁ : 0 < bellSum g w x := mul_pos (hg x) (Real.exp_pos _)
  have h₂ : 0 < bellSum f s x := mul_pos (hf x) (Real.exp_pos _)
  rw [Share,← Real.log_le_log_iff h₁ (mul_pos hp h₂),Real.log_mul hp.ne' h₂.ne',
    log_bell hf,log_bell hg]
  constructor <;> intro h <;> linarith

include hf in
theorem log_lip (h : rays f (x+u)*rays f (x-u) ≤ (5/4)*rays f x^2) :
    Real.log (rays f (x+u)) - Real.log (rays f x) ≤ u*tiltMean f x + 1/4 := by
  have hh := Real.log_le_log (mul_pos (hf _) (hf _)) h
  rw [Real.log_mul (hf _).ne' (hf _).ne',
    Real.log_mul (by norm_num) (pow_pos (hf _) 2).ne',Real.log_pow] at hh
  push_cast at hh
  linarith only [hh,Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num),
    slope_line (hf x) (hf (x-u))]

include hf hg hp in
theorem between (h : rays f (x+u)*rays f (x-u) ≤ (5/4)*rays f x^2)
    (hc : w-s ≤ 1/4) (hu : u^2 = 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hx : Share f g s w p x) (hy : Share f g s w p (x+u)) :
    Share f g s w (5/4*p) (x+t*u) := by
  have hv := log_lip hf h
  have hk := chord hg ht (by linarith : t ≤ 1)
    (by ring : x+t*u = (1-t)*x+t*(x+u))
  have hj := slope_line (hf x) (hf (x+t*u))
  have hs := (share_iff hf hg hp).mp hx
  have hr := (share_iff hf hg hp).mp hy
  have hh : (w-s)*(t-t^2) ≤ 1/16 := by
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ t-t^2 by nlinarith)]
  have hz : 1/5 ≤ Real.log (5/4) := by
    have he := Real.log_le_sub_one_of_pos (show (0:ℝ)<(5/4)⁻¹ by norm_num)
    rw [Real.log_inv] at he
    norm_num at he
    linarith
  rw [share_iff hf hg (by positivity),Real.log_mul (by norm_num) hp.ne']
  linarith only [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1-t),
    mul_le_mul_of_nonneg_left hr ht,mul_le_mul_of_nonneg_left hv ht,hk,hj,hh,ht',hz,
    congrArg (· * ((w-s)*(t-t^2))) hu]

end QXY.Pulse
