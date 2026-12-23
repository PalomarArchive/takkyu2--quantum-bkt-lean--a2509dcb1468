module

public import QXY.FourLoads
public import QXY.GrantedRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cauchy–Schwarz charges the excess order to the four separate bond factors. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}

def extra (σ τ : State m n) (x : Site n) (s : Frame n d) (a : Arc n) :=
  loadAt s a - allowance σ τ x s

theorem extra_order (ho : openSite σ τ x s) :
    countNear x s - (program σ τ x).long ≤ ∑ a ∈ half x true, extra σ τ x s a := by
  have he (a : Arc n) : loadAt s a ≤ extra σ τ x s a + allowance σ τ x s := by
    unfold extra; omega
  have hh := sum_le_sum (s:=half x true) (fun a _ => he a)
  rw [sum_add_distrib,sum_const,half_card,smul_eq_mul] at hh
  have hg : dark x s + 4*allowance σ τ x s ≤ (program σ τ x).long := by
    rw [allowance,min_eq_left ho.1]
    have := (trust σ τ x).scope
    have := ho.1
    omega
  rw [← count_dark]
  omega

theorem extra_bill (ho : openSite σ τ x s) :
    Book.bill (↑((spot x s).card-(program σ τ x).long:ℕ)) ≤
      ∑ a ∈ half x true, siteBill (extra σ τ x s a) := by
  let f (a : Arc n) := (extra σ τ x s a:ℝ)
  have hh : (↑((spot x s).card-(program σ τ x).long:ℕ):ℝ) ≤ ∑ a ∈ half x true, f a := by
    unfold f
    exact_mod_cast (Nat.sub_le_sub_right (spot_upper x s) _).trans (extra_order ho)
  have hv := sum_mul_sq_le_sq_mul_sq (half x true) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,half_card,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at hv
  unfold Book.bill siteBill
  simp only [sum_add_distrib,← mul_sum]
  unfold f at *
  linarith only [hh,(pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2).trans hv]

theorem fee_at (ha : a ∈ half x true) :
    Mosaic.offer (cardAt σ τ s) (tone s clear) a ≤ exposure (extra σ τ x s a) := by
  have he : x = src a := (mem_filter.mp ha).2
  apply (at_source ..).trans
  rw [← he]
  refine (Endpoint.accept_loss ..).trans ?_
  rw [Endpoint.loss,pair_clear]
  exact le_rfl

end QXY.Weave
