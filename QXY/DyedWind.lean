module

public import QXY.DyedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with nonzero winding after adding an arbitrary outside winding, in both directions. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray QXY.Dipole

variable {n m ν d : ℕ} {p : Settings}

theorem wind_y (s : Script n d) :
    periodSum n true (realFlow (net s)) = (wind true (reading s):ℝ) := by
  have he (e : Bond n) :
      ∑ i, (s (e,i)).1 • cross true (e,i) =
        if e.2 = true ∧ e.1.2 = column n then net s e else 0 := by
    simp only [Fintype.sum_bool,cross,coord,ite_true,column_iff,Bool.false_eq_true,ite_false,
      nsmul_eq_mul,net,counts]
    split <;> ring
  rw [wind,reading_sum,Fintype.sum_prod_type]
  simp only [he,Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,false_and,ite_false,
    true_and,add_zero]
  simp [periodSum,directed,Dipole.flip,flux,realFlow,Int.cast_sum]

theorem winding_split (i : Bool) (B : Finset (Site n)) (s : Script n d) :
    (wind i (reading s):ℝ) =
      periodSum n i (realFlow (free B s)) + (wind i (reading (strip B s)):ℝ) := by
  cases i
  · exact wind_net B s
  rw [← wind_y,net_split B,periodSum_add,wind_y]

def windsAt (i : Bool) (b : ℝ) (s : Script n d) := (wind i (reading s):ℝ) + b ≠ 0

def freeTurn (i : Bool) (b : ℝ) (y : Script n d × Current n) :=
  periodSum n i (realFlow y.2) + ((wind i (reading y.1):ℝ) + b) ≠ 0

theorem free_turn_iff (i : Bool) (b : ℝ) (B : Finset (Site n)) (s : Script n d) :
    freeTurn i b (strip B s,free B s) ↔ windsAt i b s := by
  rw [freeTurn,windsAt,winding_split i B s,add_assoc]

def loopFee (i : Bool) (B : Finset (Site n)) := prize (around n i) B * reward 8

theorem channelled_wind (p : Settings) (ν : ℕ) (σ τ : State m n) (B : Finset (Site n))
    (i : Bool) (b : ℝ) (s : Script n d) :
    loopFee i B * (∑' z, channelled p ν σ τ none B (s,z)) ≤
      3 * ∑' z, channelled p ν σ τ none B (s,z) * bit (freeTurn i b (s,z)) := by
  have he := channel_loop (profiles p (reference n) B) i
    ((wind i (reading s):ℝ) + b) (wanted σ τ none s)
  simp only [channelled,freeTurn,mul_assoc,tsum_mul_left]
  rw [mul_left_comm (loopFee i B),mul_left_comm (3:ℝ)]
  rw [mul_left_comm (loopFee i B),mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (tags_nn p ν σ τ none B s)) (remaining_nn p B s)

theorem dye_wind (h : Stable p ν) (hm : 2*ν ≤ m) (σ τ : State m n)
    (B : Finset (Site n)) (i : Bool) (b : ℝ) (d : ℕ) :
    loopFee i B * (∑' s : Script n d, dye p ν σ τ none B s) ≤
      3 * ∑' s : Script n d, dye p ν σ τ none B s * bit (windsAt i b s) := by
  have he := clean_push p ν σ τ none B d
  have hw := dye_weight h hm σ τ none B d
  have hd := he.weight hw
  have ht := (hd.mask (freeTurn i b)).sum
  have he' : (∑' s : Script n d, dye p ν σ τ none B s * bit (windsAt i b s)) =
      ∑' y : Script n d × Current n, channelled p ν σ τ none B y * bit (freeTurn i b y) := by
    simpa only [free_turn_iff] using he.integrate (g := fun y => bit (freeTurn i b y))
      (hw.mask (fun s => freeTurn i b (strip B s,free B s))).sum
  rw [he',← (shift_series hw.sum.hasSum he).tsum_eq,hd.sum.tsum_prod,ht.tsum_prod,
    ← tsum_mul_left,← tsum_mul_left]
  exact (hd.sum.prod.mul_left _).tsum_le_tsum (channelled_wind p ν σ τ B i b) (ht.prod.mul_left _)

end QXY.Bose
