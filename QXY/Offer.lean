module

public import QXY.PairBalance
public import QXY.OfferBound
public import QXY.Paired
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-clock factor with exact Gaussian mixture current distribution. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse
variable {n d : ℕ}

def netCount (r : Duo d) : ℤ := (r.1.1:ℤ)-r.2.1

def discounts (r : Duo d) :=
  bit (PairOK r.1.1 r.2.1)*ration (netCount r)

def reduced (r : Duo d) := gated r.1 * gated r.2 * discounts r

def bid (s : Script n d) (a : Arc n) :=
  stencil (s a) * if a.2 then 1 else discounts (groupSlots n d s a.1)

theorem discounts_nn (r : Duo d) : 0 ≤ discounts r := mul_nonneg (bit_nn _) (ration_nn _)
theorem discounts_le (r : Duo d) : discounts r ≤ 1 :=
  (mul_le_of_le_one_left (ration_nn _) (bit_le _)).trans (ration_le _)

theorem bid_nn (s : Script n d) (a : Arc n) : 0 ≤ bid s a := by
  refine mul_nonneg (stencil_nn _) ?_
  split
  · exact zero_le_one
  exact discounts_nn _

theorem bid_le (s : Script n d) (a : Arc n) : bid s a ≤ 1 := by
  refine (mul_le_of_le_one_right (stencil_nn _) ?_).trans (stencil_le _)
  split
  · exact le_rfl
  exact discounts_le _

def qualityFloor : ℝ := 1-1/2500000000

theorem qualityFloor_bounds : 0 ≤ qualityFloor ∧ qualityFloor ≤ 1 := by norm_num [qualityFloor]

theorem bid_high {s : Script n d} {x : Site n} (hf : Few 42 x s)
    {a : Arc n} (ha : hit x a) : qualityFloor ≤ bid s a := by
  rw [bid,stencil_small (hf _ ha),one_mul]
  rcases a with ⟨e,i⟩
  cases i
  · have h₀ := hf _ ha
    have h₁ := hf (e,true) (by simpa [hit,src,dst,or_comm] using ha)
    change qualityFloor ≤ discounts (s (e,false),s (e,true))
    have he : PairOK (s (e,false)).1 (s (e,true)).1 := .inl ⟨h₀,h₁⟩
    simp only [discounts,bit_true he,one_mul]
    apply ration_high
    change ((↑(s (e,false)).1:ℤ)-(s (e,true)).1).natAbs ≤ 42
    omega
  exact qualityFloor_bounds.2

theorem offer_pair {s : Script n d} (a : Arc n) (hh : bid s a ≠ 0) (hv : bid s (rev a) ≠ 0) :
    Checked (s a) ∧ PairOK (s a).1 (s (rev a)).1 := by
  refine ⟨stencil_active fun h => hh (by rw [bid,h,zero_mul]),?_⟩
  have hf (e : Bond n) (h : bid s (e,false) ≠ 0) : PairOK (s (e,false)).1 (s (e,true)).1 := by
    by_contra hn
    apply h
    simp [bid,discounts,groupSlots,hn,bit]
  rcases a with ⟨e,i⟩
  cases i
  · exact hf e hh
  exact (pair_swap ..).mpr (hf e hv)

def screened (r : Duo d) := gated r.1 * gated r.2 * bit (PairOK r.1.1 r.2.1)

theorem reduced_weight (d : ℕ) : Weight (reduced (d := d)) := by
  have hw := gated_weight d
  exact (hw.pair hw).test discounts_nn discounts_le

set_option maxHeartbeats 600000 in
theorem reduced_push (d : ℕ) : Push (reduced (d := d)) netCount targetMass := by
  have hw := gated_weight d
  have he : Weight (screened (d := d)) := (hw.pair hw).mask (fun r => PairOK r.1.1 r.2.1)
  have hh : Push (screened (d := d)) (fun r => (r.1.1,r.2.1)) pairedCount :=
    ((gated_count d).pair hw (gated_count d) hw).test (fun z => bit (PairOK z.1 z.2))
  have ht : Push (screened (d := d)) netCount netRef := hh.trans he pair_push
  have hg := ht.test ration
  have hr (j : ℤ) : netRef j * ration j = targetMass j :=
    mul_div_cancel₀ (targetMass j) (netRef_pos j).ne'
  have hf : reduced (d := d) = fun x => screened x * ration (netCount x) := by
    funext x
    simp only [reduced,screened,discounts,mul_assoc]
  rw [hf]
  simp only [hr] at hg
  exact hg

end QXY.Mark
