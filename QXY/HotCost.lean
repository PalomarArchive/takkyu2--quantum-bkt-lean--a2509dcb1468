module

public import QXY.Inserted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! High-temperature price of marking an entire directed subword, with the endpoint insertion included. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {m n ν : ℕ} {s β r : ℝ} {B : Op m n} {f : Arc n → ℝ}

def Hot (ν : ℕ) (β : ℝ) := β*(16*scale ν β) ≤ 1/32

theorem hot_price (hb : 0 < β) (hf : SmallFlux f) (v : List (Arc n)) (h : Hot ν β) :
    Real.exp (bill ν β (rise β (amplified β f v)) β) ≤ 2 * 2^v.length := by
  have he := scale_pos ν β
  have h₁ := mul_le_mul_of_nonneg_right (add_le_add (total_cost hb.le hf v) (le_refl β))
    (by positivity : 0 ≤ 16*scale ν β)
  have h₂ : (4*β+v.length*(20*β)+β)*(16*scale ν β) ≤ 5/8 + (v.length:ℝ)*(5/8) := by
    unfold Hot at h
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v.length)]
  have h₃ : Real.exp (5/8) ≤ 2 :=
    (Real.exp_le_two_add_div_two_sub (by norm_num : (0:ℝ) ≤ 5/8) (by norm_num)).trans (by norm_num)
  refine (Real.exp_le_exp.mpr (h₁.trans h₂)).trans ?_
  rw [Real.exp_add,Real.exp_nat_mul]
  exact mul_le_mul h₃ (pow_le_pow_left₀ (Real.exp_pos _).le h₃ _) (by positivity) (by norm_num)

theorem hot_trace (h : ν ≤ m+1) (hb : 0 < β) (ht : Test β B r)
    (hf : SmallFlux f) (v : List (Arc n)) (hh : Hot ν β) :
    (exp (liftBox m ν β (amplified β f v)) * B).trace ≤
      r * (2 * 2^v.length * partition m n ν β) := by
  have he (e : Arc n) : amplified β f v e ≤ 22*β := by
    apply (amplified_extra hb.le hf v e).trans
    split <;> linarith [mul_le_mul_of_nonneg_left (hf.exp_le e) hb.le]
  have hu (e : Arc n) : evenWeight (amplified β f v) e - β ≤ 10000*β := by
    rw [evenWeight]
    linarith [he e,he (rev e)]
  refine (test_bill h hb ht (amplified_nn hb.le f v) (amplified_ge hb.le hf v) hu).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hot_price hb hf v hh) (partition_pos m n ν hb.le).le) ht.nn

def marked (ν : ℕ) (s β : ℝ) (B : Op m n) (f : Arc n → ℝ) (v : List (Arc n))
    (p : Page n) := contribution ν s β (standard n) B p * factor (amplified 1 f v) (hops p)

theorem marked_nn (hs : Height m ν s) (hb : 0 ≤ β) (hB : PositiveEntries B)
    (f : Arc n → ℝ) (v : List (Arc n)) (p : Page n) : 0 ≤ marked ν s β B f v p :=
  mul_nonneg (contribution_nn hs hb (standard_slots _) hB p)
    (factor_nn (amplified_nn zero_le_one f v) _)

theorem marked_sum (hs : Height m ν s) (hb : 0 ≤ β) (hB : PositiveEntries B)
    (f : Arc n → ℝ) (v : List (Arc n)) :
    HasSum (marked ν s β B f v) (exp (liftBox m ν β (amplified β f v))*B).trace := by
  have he : (fun e => β * amplified 1 f v e) = amplified β f v := by
    funext e
    simp [amplified,mul_assoc]
  have ht := contribution_sum hs hb (standard_slots n) (amplified_nn zero_le_one f v) hB
  rw [field_scale,he] at ht
  simpa only [standard,mul_one,marked,liftBox] using! ht

theorem marked_get (hs : Height m ν s) (hb : 0 ≤ β) (hB : PositiveEntries B)
    (f : Arc n → ℝ) {v : List (Arc n)} {p : Page n} (nd : v.Nodup) (he : v ⊆ hops p) :
    (16:ℝ)^v.length * (contribution ν s β (standard n) B p * Real.exp (fieldSum f (hops p))) ≤
      marked ν s β B f v p := by
  rw [marked,amplified_factor,factor_const,one_pow,one_mul,mul_comm ((16:ℝ)^v.length),← mul_assoc _ (Real.exp _) (factor _ _)]
  exact mul_le_mul_of_nonneg_left (boost_factor nd he) (mul_nonneg
    (contribution_nn hs hb (standard_slots _) hB p) (Real.exp_pos _).le)

end QXY.Bose
