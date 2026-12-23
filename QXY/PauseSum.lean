module

public import QXY.DoubleClock
public import QXY.Deflate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact summation of the independent diagonal clock at each site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {m ν n d : ℕ} {a t b : ℝ}

def duration (ν : ℕ) (t : ℝ) := t * (ν:ℝ)⁻¹
def rebate (m ν : ℕ) (t : ℝ) := Real.exp (-(duration ν t)*room m ν)

theorem rebate_pos (m ν : ℕ) (t : ℝ) : 0 < rebate m ν t := Real.exp_pos _

def residence (m ν : ℕ) (t : ℝ) (x : Site n) (s : Script n d) (v a : ℝ) :=
  rebate m ν t * ∑' r : Slot d, clock t r * pause m ν x s v a r

theorem clock_constant (ht : 0 ≤ t) (hb : 0 ≤ b) (d : ℕ) :
    HasSum (fun r : Slot d => clock t r * b^r.1) (Real.exp (t*b)) := by
  refine (clock_total (mul_nonneg ht hb) d).congr_fun fun r => ?_
  rw [clock,clock,poisson,poisson,mul_pow]
  ring

theorem pause_nn (m ν : ℕ) (x : Site n) (s : Script n d) (v a : ℝ) (r : Slot d) :
    0 ≤ pause m ν x s v a r := prod_nonneg fun _ _ => diag_nn ..

theorem residence_nn (ht : 0 ≤ t) (m ν : ℕ) (x : Site n) (s : Script n d) (v a : ℝ) :
    0 ≤ residence m ν t x s v a :=
  mul_nonneg (rebate_pos ..).le
    (tsum_nonneg fun _ => mul_nonneg (clock_nn ht _) (pause_nn ..))

def levels (x : Site n) (s : Script n d) (v : ℝ) (r : Slot d) (i : Fin r.1) :=
  v + previous x s ⟨stamp r i,.inr x,i.val⟩

theorem pause_le {x : Site n} {s : Script n d} {v : ℝ} (r : Slot d)
    (h : ∀ i, diagRate m ν a (levels x s v r i) ≤ b) :
    pause m ν x s v a r ≤ b^r.1 := by
  exact (prod_le_prod₀ (s:=univ) (f:=fun i : Fin r.1 => diagRate m ν a (levels x s v r i))
    (g:=fun _ => b) (fun _ _ => diag_nn ..) (fun i _ => h i)).trans_eq (by simp)

theorem pause_summable (ht : 0 ≤ t) (ha : 0 ≤ a) (m ν : ℕ)
    (x : Site n) (s : Script n d) (v : ℝ) :
    Summable fun r : Slot d => clock t r * pause m ν x s v a r := by
  have hr : 0 ≤ room m ν := sq_nonneg _
  refine Summable.of_nonneg_of_le (fun r => mul_nonneg (clock_nn ht _) (pause_nn ..))
    (fun r => mul_le_mul_of_nonneg_left (pause_le r ?_) (clock_nn ht _))
    (clock_constant ht (show 0 ≤ (ν:ℝ)⁻¹ * room m ν by positivity) d).summable
  intro i
  exact mul_le_mul_of_nonneg_left (max_le hr (sub_le_self _ (mul_nonneg ha (sq_nonneg _))))
    (by positivity)

theorem residence_upper {x : Site n} {s : Script n d} {v : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hb : b ≤ room m ν) (h : ∀ r : Slot d, ∀ i, b ≤ a * (levels x s v r i - ν)^2) :
    residence m ν t x s v a ≤ Real.exp (-(duration ν t)*b) := by
  have he := clock_constant ht
    (mul_nonneg (by positivity : 0 ≤ (ν:ℝ)⁻¹) (sub_nonneg.mpr hb)) d
  rw [residence,rebate]
  refine le_trans (mul_le_mul_of_nonneg_left (hasSum_le ?_
    (pause_summable ht ha m ν x s v).hasSum he) (Real.exp_pos _).le) ?_
  · intro r
    refine mul_le_mul_of_nonneg_left (pause_le r fun i =>
      mul_le_mul_of_nonneg_left (max_le (sub_nonneg.mpr hb) (sub_le_sub_left (h r i) _))
        (by positivity)) (clock_nn ht _)
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by unfold duration; ring))

theorem residence_lower {x : Site n} {s : Script n d} {v : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (h : ∀ r : Slot d, ∀ i, a * (levels x s v r i - ν)^2 ≤ b) :
    Real.exp (-(duration ν t)*b) ≤ residence m ν t x s v a := by
  let z := max 0 (room m ν - b)
  have hz : 0 ≤ (ν:ℝ)⁻¹*z := mul_nonneg (by positivity) (le_max_left ..)
  have he := clock_constant ht hz d
  rw [residence,rebate]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hasSum_le ?_ he
    (pause_summable ht ha m ν x s v).hasSum) (Real.exp_pos _).le)
  · rw [← Real.exp_add,Real.exp_le_exp,duration]
    have hh := mul_le_mul_of_nonneg_left (show room m ν - b ≤ z from le_max_right ..)
      (show 0 ≤ t*(ν:ℝ)⁻¹ by positivity)
    linarith
  intro r
  refine mul_le_mul_of_nonneg_left ?_ (clock_nn ht _)
  rw [← Fintype.card_fin r.1,← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => hz) fun i _ =>
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left (h r i) _)) (by positivity)

end QXY.Bose
