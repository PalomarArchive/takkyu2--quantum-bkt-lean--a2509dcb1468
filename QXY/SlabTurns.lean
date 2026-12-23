module

public import QXY.Reservoir
public import QXY.TotalWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For the physical two-interval law, add the two winding numbers before testing the event. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Matrix

variable {m n ν : ℕ} {a c : ℝ}

def reaches (i : Bool) (z : Page n × Page n) := wind i (arcs (stitch z)) ≠ 0

def byPair (ν : ℕ) (a c : ℝ) (σ τ : State m n) (i : Bool) (z : Page n × Page n) :=
  sheet ν c τ σ z.1 * sheet ν a σ τ z.2 * bit (reaches i z)

theorem reaches_iff (z : Page n × Page n) (i : Bool) :
    ((wind i (hops z.2):ℝ) + turns i z.1 ≠ 0) ↔ reaches i z := by
  have he : wind i (arcs (stitch z)) = wind i (hops z.1) + wind i (hops z.2) := by
    simp [stitch,decodeTape,hops,script,wind,arcs]
  rw [reaches,he,turns,add_comm,← Int.cast_add,Int.cast_ne_zero]

theorem byPair_weight (ha : 0 ≤ a) (hc : 0 ≤ c) (ν : ℕ) (σ τ : State m n) (i : Bool) :
    Weight (byPair ν a c σ τ i) :=
  ((sheet_weight hc ν τ σ).pair (sheet_weight ha ν σ τ)).mask (reaches i)

def windingMass (m n ν : ℕ) (a : ℝ) (hc : 0 ≤ c) (i : Bool) :=
  measured ν a (standard n) (pureRate n) none (reservoir m n ν hc i) i
    (lightTurn (reservoir m n ν hc i))

theorem turn_pairs (ha : 0 ≤ a) (hc : 0 ≤ c) (m n ν : ℕ) (i : Bool) :
    windingMass m n ν a hc i =
      ∑ σ : State m n, ∑ τ, ∑' z, byPair ν a c σ τ i z := by
  let g (k : Ends m n) := remainderWt ν c k *
    (∑' p, sheet ν a k.1.1 k.1.2 p * bit (reaches i (k.2,p)))
  have hg (k : Ends m n) : 0 ≤ g k := mul_nonneg ((ends_law hc m n ν).nn k)
    (tsum_nonneg fun p => mul_nonneg ((sheet_weight ha ν k.1.1 k.1.2).nn p) (bit_nn _))
  have hs : Summable g := by
    refine (summable_prod_of_nonneg hg).mpr ⟨fun x => ?_,(hasSum_fintype _).summable⟩
    have hh := (byPair_weight ha hc ν x.1 x.2 i).sum.prod
    simp only [byPair,mul_assoc,tsum_mul_left] at hh
    exact hh
  have he : windingMass m n ν a hc i = ∑' k, g k := by
    unfold windingMass measured
    apply tsum_congr (β:=Ends m n)
    intro k
    change remainderWt ν c k * _ = _
    apply congrArg (remainderWt ν c k * ·)
    refine tsum_congr fun p => ?_
    simp only [played,endOp,mul_one,unit_factors,sheet,ticket,lightTurn,reservoir]
    rw [reaches_iff (k.2,p)]
  rw [he,hs.tsum_prod,tsum_fintype,Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [(byPair_weight ha hc ν σ τ i).sum.tsum_prod]
  simp only [g,remainderWt,byPair,mul_assoc,tsum_mul_left]

end QXY.Bose
