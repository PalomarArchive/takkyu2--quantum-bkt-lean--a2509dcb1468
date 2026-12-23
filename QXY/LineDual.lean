module

public import QXY.InwardEdges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An affine test on a segment controls both endpoints relative to the interior average. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m r h i j k N : ℕ} {a b c t z : ℝ} {f g : ℕ → ℝ}

def lineMean (N : ℕ) (v : ℕ → ℝ) := (∑ i ∈ range N, v i)/N

def affineTest (N : ℕ) (a b : ℝ) (i : ℕ) := (a+b)/N*i-a

theorem affine_edge (hN : 0 < N) (a b : ℝ) (v : ℕ → ℝ) :
    ∑ i ∈ range (N+1), affineTest N a b i * (v (i+1)-v i) =
      a*v 0 + b*v (N+1) - (a+b)*lineMean N (fun i => v (i+1)) := by
  have ht (i : ℕ) : affineTest N a b i * (v (i+1)-v i) =
      (affineTest N a b (i+1)*v (i+1)-affineTest N a b i*v i) - (a+b)/N*v (i+1) := by
    unfold affineTest
    push_cast
    ring
  rw [sum_range_succ]
  conv_lhs =>
    lhs
    arg 2
    ext i
    rw [ht]
  rw [sum_sub_distrib,sum_range_sub (fun i => affineTest N a b i*v i),← mul_sum,
    show affineTest N a b N=b by unfold affineTest; field_simp; ring,
    show affineTest N a b 0= -a by simp [affineTest],lineMean]
  ring

def totalAffine (u a b : ℝ) :=
  u*a^2 - a*b*u*(u-1) + b^2*(u-1)*u*(2*u-1)/6

theorem affine_sq (hN : 0 < N) (a b : ℝ) :
    ∑ i ∈ range (N+1), (affineTest N a b i)^2 =
      ((N:ℝ)+1)/4*(a-b)^2 + ((N:ℝ)+1)*(N+2:ℝ)/(12*N)*(a+b)^2 := by
  have ht (i : ℕ) : (affineTest N a b i)^2 =
      totalAffine ↑(i+1:ℕ) a ((a+b)/N) - totalAffine i a ((a+b)/N) := by
    unfold totalAffine affineTest
    push_cast
    ring
  simp_rw [ht]
  rw [sum_range_sub (fun i => totalAffine i a ((a+b)/N))]
  unfold totalAffine
  push_cast
  field_simp
  ring

theorem affine_price (hN : 11 ≤ N) (hm : (N:ℝ)+1 = 2*m) (a b : ℝ) :
    ∑ i ∈ range (N+1), (affineTest N a b i)^2 ≤
      (m:ℝ)*(a^2+b^2-5/17*(a+b)^2) := by
  rw [affine_sq (by omega),hm]
  have ht : (11:ℝ) ≤ N := by exact_mod_cast hN
  have hd : 2*(m:ℝ)*(N+2:ℝ)/(12*N) ≤ m*(1/2-5/17:ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [show 0 ≤ (m:ℝ) by positivity]
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (a+b))]

def lineWork (N : ℕ) (v : ℕ → ℝ) := ∑ i ∈ range N, (v (i+1)-v i)^2

theorem two_endpoints (hN : 11 ≤ N) (hm : (N:ℝ)+1 = 2*m) (c : ℝ) (v : ℕ → ℝ) :
    (v 0-c)^2+(v (N+1)-c)^2 ≤
      (m:ℝ)*lineWork (N+1) v + 17/5*(lineMean N (fun i => v (i+1))-c)^2 := by
  set a := v 0-c
  set b := v (N+1)-c
  have hp : (0:ℝ) < m := by linarith [show (0:ℝ) ≤ N by positivity]
  have ht (i : ℕ) : 2*m*(affineTest N a b i * (v (i+1)-v i)) ≤
      (affineTest N a b i)^2 + (m:ℝ)^2 * (v (i+1)-v i)^2 := by
    linarith only [sq_nonneg (affineTest N a b i-m*(v (i+1)-v i))]
  have he := sum_le_sum (s:=range (N+1)) (fun i _ => ht i)
  rw [← mul_sum,affine_edge (by omega),sum_add_distrib,← mul_sum] at he
  have hu := affine_price hN hm a b
  have hh := mul_nonneg hp.le (sq_nonneg (5*(a+b)-17*(lineMean N (fun i => v (i+1))-c)))
  apply le_of_mul_le_mul_left _ hp
  dsimp only [a,b,lineWork] at *
  linarith only [he,hu,hh]

end QXY.Rings
