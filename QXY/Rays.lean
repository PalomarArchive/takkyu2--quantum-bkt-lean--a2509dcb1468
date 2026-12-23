module

public import QXY.ReadRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each row of the moment sum is a reflected pair of exponentials. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough

def tilt (r : Node) := Real.log ((r.1:ℝ) / radix)
def coeff (r : Node) : ℝ := (r.2:ℝ)/resolution
def rowPair (r : Node) (x : ℝ) :=
  coeff r * (Real.exp (tilt r*x)+Real.exp (-(tilt r*x)))

abbrev Index (l : List Node) := Fin l.length × Bool
def slope (l : List Node) (j : Index l) :=
  if j.2 then tilt (l.get j.1) else -tilt (l.get j.1)

def rays (l : List Node) (x : ℝ) :=
  ∑ j : Index l, coeff (l.get j.1)*Real.exp (slope l j * x)

def bellSum (l : List Node) (δ x : ℝ) := rays l x * Real.exp (-δ*x^2)

theorem coeff_nn (r : Node) : 0 ≤ coeff r := div_nonneg (Nat.cast_nonneg _) resolution_pos.le

theorem rays_list (l : List Node) (x : ℝ) :
    rays l x = (l.map (fun r => rowPair r x)).sum := by
  rw [rays,Fintype.sum_prod_type]
  conv_rhs => rw [← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  simp [rowPair,slope,mul_add]

theorem rays_even (l : List Node) (x : ℝ) : rays l (-x) = rays l x := by
  simp only [rays_list,rowPair,mul_neg,neg_neg,add_comm]

theorem rays_nn (l : List Node) (x : ℝ) : 0 ≤ rays l x :=
  sum_nonneg fun _ _ => mul_nonneg (coeff_nn _) (Real.exp_pos _).le

theorem bellSum_even (l : List Node) (δ x : ℝ) : bellSum l δ (-x) = bellSum l δ x := by
  rw [bellSum,rays_even,neg_sq]; rfl

theorem bellSum_nn (l : List Node) (δ x : ℝ) : 0 ≤ bellSum l δ x :=
  mul_nonneg (rays_nn ..) (Real.exp_pos _).le

def digits (j : ℕ) := (resolution:ℝ)*radix^j
theorem digits_pos (j : ℕ) : 0 < digits j := by
  have := resolution_pos; have := radix_pos; unfold digits; positivity

theorem row_value (r : Node) (h : radix ≤ r.1) (j : ℕ) :
    rowPair r j * digits j = raw j r := by
  have hc := node_pos h
  have hr := radix_pos
  have hs := resolution_pos
  rw [rowPair,tilt,mul_comm _ (j:ℝ),Real.exp_neg,Real.exp_nat_mul,
    Real.exp_log (div_pos hc hr),coeff,digits,raw,div_pow,show 2*j=j+j by omega,pow_add]
  field_simp

theorem rays_value (l : List Node) (h : valid l = true) (j : ℕ) :
    rays l j * digits j = Rough.moment j l := by
  rw [rays_list]
  induction l with
  | nil => simp [Rough.moment]
  | cons x l ih =>
    have hh := valid_iff.mp h
    have ht := ih (valid_iff.mpr fun y hy => hh y (List.mem_cons_of_mem _ hy))
    simp only [Rough.moment,List.map_cons,List.sum_cons,add_mul,
      row_value x (hh x List.mem_cons_self).1] at ht ⊢
    rw [ht]

end QXY.Pulse
