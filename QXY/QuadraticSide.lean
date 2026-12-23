module

public import QXY.CardinalSide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate the discrete second and fourth moments of each side. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def coefR (m : ℝ) := (m+1/2)*m*(m+1)*(4*m^2+4*m-3)/45
def coefT (m : ℝ) := m*(4*m^2-1)/3
def mean2 (m : ℝ) := m*(m+1)/3
def spacing (m : ℝ) := 1/(m+1/2)

def accu (a b t : ℝ) :=
  a^2*t + (2*a*b)*((t-1)*t*(2*t-1)/6) + b^2*((t-1)*t*(2*t-1)*(3*t^2-3*t-1)/30)

theorem accu_step (a b : ℝ) (m i : ℕ) :
    (a+b*((slot m i:ℤ):ℝ)^2)^2 =
      accu a b (↑(i+1:ℕ)-m) - accu a b (↑i-m) := by
  unfold accu slot
  push_cast
  ring

theorem radial_cost_total (m : ℕ) (a b : ℝ) :
    4 * ∑ i ∈ range (2*m+1), (a+b*(((slot m i:ℤ):ℝ)^2-mean2 m))^2 =
    8*((m+1/2:ℝ)*a^2 + coefR m*b^2) := by
  have hh := sum_range_sub (fun i : ℕ => accu (a-b*mean2 m) b (↑i-m)) (2*m+1)
  have hs (i : ℕ) : (a+b*(((slot m i:ℤ):ℝ)^2-mean2 m))^2 =
      (a-b*mean2 m+b*((slot m i:ℤ):ℝ)^2)^2 := by ring
  simp_rw [hs,accu_step,hh]
  unfold accu mean2 coefR
  push_cast
  ring

def tangSum (t : ℝ) := (4*t^3-t)/3

theorem tang_cost_total (m : ℕ) (b : ℝ) :
    4 * ∑ i ∈ range (2*m), (b*(2*((slot m i:ℤ):ℝ)+1))^2 =
    8*(coefT m*b^2) := by
  have hh := sum_range_sub (fun i : ℕ => tangSum (↑i-m)*b^2) (2*m)
  have hs (i : ℕ) : (b*(2*((slot m i:ℤ):ℝ)+1))^2 =
      tangSum (↑(i+1:ℕ)-m)*b^2 - tangSum (↑i-m)*b^2 := by
    unfold tangSum slot
    push_cast
    ring
  simp_rw [hs,hh]
  unfold tangSum coefT
  push_cast
  ring

end QXY.Rings
