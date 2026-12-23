module

public import QXY.ThreeHarvest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A falling factorial gives the exact comparison recurrence after the degree cutoff. Continue it by a geometric bound. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {F : Mark.Field I} {S T : Finset I} {e t : I → ℝ}

def bulkLimit (k : ℕ) : ℝ := k.descFactorial 122 /
  ((Nat.descFactorial 244 122:ℝ)*2^(k-244))

def endLimit (k : ℕ) := (3/4:ℝ)^870*(7/12)^(k-870)

theorem bulk_pos : (0:ℝ) < Nat.descFactorial 244 122 := by
  exact_mod_cast (Nat.descFactorial_pos.mpr (by decide : 122 ≤ 244))

theorem bulk_base : bulkLimit 244 = 1 := by
  rw [bulkLimit,Nat.sub_self,pow_zero,mul_one,div_self bulk_pos.ne']

theorem bulk_step (k : ℕ) (hk : 244 < k) :
    (k:ℝ)*(1/2)*bulkLimit (k-1) ≤ (k-122:ℝ)*bulkLimit k := by
  have he := Nat.succ_descFactorial (k-1) 122
  rw [Nat.sub_add_cancel (by omega)] at he
  have hv := Nat.cast_le (α:=ℝ) |>.mpr he.ge
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_ofNat] at hv
  have ht := bulk_pos
  rw [bulkLimit,bulkLimit,show k-244=k-1-244+1 by omega,pow_succ]
  field_simp
  exact hv

set_option maxRecDepth 2000 in
set_option exponentiation.threshold 1000 in
theorem bulk_switch : bulkLimit 870 ≤ endLimit 870 := by
  have h : Nat.descFactorial 870 122 * 4^870 ≤
      3^870 * (Nat.descFactorial 244 122 * 2^(870-244)) := by decide
  rw [bulkLimit,endLimit,Nat.sub_self,pow_zero,mul_one,div_pow,
    div_le_div_iff₀ (mul_pos bulk_pos (by positivity)) (by positivity)]
  exact_mod_cast h

theorem end_step (k : ℕ) (hk : 870 < k) :
    (k:ℝ)*(1/2)*endLimit (k-1) ≤ (k-122:ℝ)*endLimit k := by
  have hh : (870:ℝ) < k := by exact_mod_cast hk
  rw [endLimit,endLimit,show k-870=k-1-870+1 by omega,pow_succ (7/12:ℝ) _,← mul_assoc _ _ (7/12:ℝ),
    ← mul_assoc _ _ (7/12:ℝ),mul_right_comm _ _ (7/12:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem Calibrated.tail (h : Calibrated F) (a : Chronology F S t e) (hs : 870 ≤ S.card) :
    cut F S ≤ endLimit S.card := by
  refine h.reduce (by decide) hs (fun T ht he => ?_) end_step
  refine le_trans ?_ bulk_switch
  rw [← he]
  refine h.reduce (by decide) (by omega) (fun U hu hv => ?_) bulk_step
  rw [bulk_base]
  refine (h.pays (a.sub (hu.trans ht)) (by omega)).trans ?_
  exact prod_le_one₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ =>
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg (F.atHop i U)]⟩

end QXY.Polar
