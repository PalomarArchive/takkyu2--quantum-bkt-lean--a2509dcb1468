module

public import QXY.MarkParams
public import QXY.Palette
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Testing joint exceptional events with different costs per kind of failure. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough

variable {X Y : Type} {w : Y → ℝ} {P Q : X → Y → Prop}

theorem all_product (P : X → Y → Prop) (S : Finset X) (y : Y) :
    (∏ x ∈ S, bit (P x y)) = bit (AllIn P S y) := by
  by_cases h : AllIn P S y
  · rw [bit_true h]
    exact prod_eq_one fun x hx => bit_true (h x hx)
  rw [bit_false h]
  unfold AllIn at h
  push Not at h
  obtain ⟨x,hx,hf⟩ := h
  exact prod_eq_zero hx (bit_false hf)

def Cost (b : ℝ) (w : Y → ℝ) (P : X → Y → Prop) :=
  ∀ S : Finset X, (∑' y, w y * bit (AllIn P S y)) ≤ (budget*b)^S.card * (∑' y, w y)

def test (b : ℝ) (P : X → Y → Prop) (x : X) (y : Y) :=
  budget + bit (P x y)/b

def probeCost (b : ℝ) (P : X → Y → Prop) (S : Finset X) (y : Y) := ∏ x ∈ S, test b P x y

variable {b : ℝ} (hb : 0 < b)
include hb

theorem test_nonneg (P : X → Y → Prop) (x : X) (y : Y) : 0 ≤ test b P x y :=
  add_nonneg budget_pos.le (div_nonneg (bit_nn _) hb.le)

theorem probe_sum (hw : Weight w) (P : X → Y → Prop) (S : Finset X) :
    Summable (fun y => w y * probeCost b P S y) :=
  (hw.test (fun y => prod_nonneg fun x _ => test_nonneg hb P x y)
    (b := (budget + 1/b)^S.card) (fun y => by
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => test_nonneg hb _ _ _) fun _ _ =>
        add_le_add_right (div_le_div_of_nonneg_right (bit_le _) hb.le) _)).sum

theorem probe_mean (hw : Weight w) (hp : Cost b w P) (S : Finset X) :
    ∑' y, w y * probeCost b P S y ≤ (budget+budget)^S.card * (∑' y, w y) := by
  let g (s : Finset X) (y : Y) :=
    budget^(S \ s).card * (w y * bit (AllIn P s y) / b^s.card)
  have h (s : Finset X) : Summable (g s) :=
    (((hw.mask (AllIn P s)).sum.div_const _).mul_left _)
  have he (y : Y) : w y * probeCost b P S y = ∑ s ∈ S.powerset, g s y := by
    unfold probeCost test
    simp_rw [add_comm budget]
    rw [prod_add,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [prod_div_distrib,all_product,prod_const,prod_const]
    unfold g
    ring
  simp only [he]
  rw [Summable.tsum_finsetSum (f := g) (fun i _ => h i),← prod_const,prod_add,sum_mul]
  refine sum_le_sum fun s _ => ?_
  simp only [g,tsum_mul_left,tsum_div_const,prod_const]
  rw [mul_comm (budget^s.card),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg budget_pos.le _)
  rw [div_le_iff₀ (pow_pos hb _)]
  exact (hp s).trans_eq (by rw [mul_pow]; ring)

end QXY.Mark
