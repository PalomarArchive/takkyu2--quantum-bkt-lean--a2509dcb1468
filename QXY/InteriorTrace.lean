module

public import QXY.LineVariation
public import QXY.CardinalSide
public import QXY.SideCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Trace estimate for the four sides of a square, omitting corners. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m r h i j k N : ℕ} {a b c t z : ℝ} {f g : ℕ → ℝ}

abbrev Table := ℕ → ℕ → ℝ

def turned (V : Table) : Table := fun i j => V j i

def heart (N : ℕ) (V : Table) := lineMean N (interiorMeans N V)
def boundaryPair (N : ℕ) (V : Table) (c : ℝ) :=
  ∑ j ∈ range N, ((V 0 (j+1)-c)^2+(V (N+1) (j+1)-c)^2)

theorem turned_heart (N : ℕ) (V : Table) : heart N (turned V) = heart N V := by
  simp only [heart,lineMean,interiorMeans,turned,← sum_div]
  rw [sum_comm]

theorem trace_pair (hN : 11 ≤ N) (hm : (N:ℝ)+1 = 2*m) (V : Table) :
    boundaryPair N V (heart N V) ≤
      (m:ℝ)*parallelCost N (turned V) + 5/7*m*parallelCost N V := by
  have ht := sum_le_sum (s:=range N) (fun j _ =>
    two_endpoints hN hm (heart N V) (fun i => V i (j+1)))
  conv_rhs at ht => rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact ht.trans (add_le_add le_rfl (interior_variation hN hm V))

theorem trace_square (hN : 11 ≤ N) (hm : (N:ℝ)+1 = 2*m) (V : Table) :
    boundaryPair N V (heart N V) + boundaryPair N (turned V) (heart N V) ≤
      12/7*(m:ℝ)*(parallelCost N V + parallelCost N (turned V)) := by
  have hv := trace_pair hN hm V
  have ht := trace_pair hN hm (turned V)
  rw [turned_heart,show turned (turned V) = V by rfl] at ht
  linarith only [hv,ht]

def layout (m : ℕ) (f : Plane → ℝ) : Table :=
  fun i j => f (slot m i,slot m j)

theorem line_back (N : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ range (2*N+1), f (-(slot N j)) = ∑ j ∈ range (2*N+1), f (slot N j) := by
  rw [← sum_range_reflect (fun j => f (slot N j)) (2*N+1)]
  refine sum_congr rfl fun j hj => ?_
  congr 1
  have := mem_range.mp hj
  unfold slot
  omega

theorem trace_ends {f : Plane → ℝ} (hr : r+1 = m) (hN : N = 2*r+1) (c : ℝ) :
    variance m f c ≤
    boundaryPair N (layout m f) c + boundaryPair N (turned (layout m f)) c := by
  subst m N
  have h : variance (r+1) f c ≤
      ∑ p ∈ univ ×ˢ range (2*r+1), (f (rail r p).1 - c)^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (rails r) (fun _ _ _ => sq_nonneg _)).trans ?_
    exact sum_image_le_of_nonneg (f:=fun e : Edge => (f e.1-c)^2) (fun _ _ => sq_nonneg _)
  refine h.trans_eq ?_
  have hu : (univ : Finset Face) = {(false,false),(false,true),(true,false),(true,true)} := by decide
  rw [sum_product,hu]
  simp (disch:=decide) only [sum_insert,sum_singleton,rail,spinPoint,turned,layout,boundaryPair,
    sum_add_distrib,show ∀ j, slot (r+1) (j+1) = slot r j by intro j; unfold slot; omega,
    show slot (r+1) 0 = -((r:ℤ)+1) by unfold slot; omega,
    show slot r (2*r+1) = (r:ℤ)+1 by unfold slot; omega]
  rw [line_back r (fun j => (f (j,(r:ℤ)+1)-c)^2),
    line_back r (fun j => (f (-((r:ℤ)+1),j)-c)^2)]
  ring

end QXY.Rings
