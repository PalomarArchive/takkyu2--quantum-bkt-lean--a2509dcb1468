module

public import QXY.FieldCube
public import QXY.CropTail
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rational upper bounds for the two active ranges and their stopping losses. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

namespace Field

variable (F : Field I) {R : ℝ}

theorem exp_fence {x a : ℝ} {k : ℕ} (hk : 0 < k) (hx : 0 ≤ x) (h : x < k)
    (hc : (1/(1-x/k))^k ≤ a) : Real.exp x ≤ a := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have he := Real.exp_bound_div_one_sub_of_interval (div_nonneg hx hp.le)
    ((div_lt_one hp).mpr h)
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he k
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne'] at hh
  exact hh.trans hc

def narrow := |F.c| ≤ 7/40 ∧ F.h ≤ 1/3200
def fee (x : ℝ) := toll (7/40+x/3200) (x/3200)

theorem main_fee : Real.exp (fee 576) ≤ 29/25 := by
  refine exp_fence (k := 32) (by decide) ?_ ?_ ?_ <;> norm_num [fee,toll]

theorem short_fee : Real.exp (fee 382) ≤ 109/100 := by
  refine exp_fence (k := 64) (by decide) ?_ ?_ ?_ <;> norm_num [fee,toll]

theorem valid_half {d : ℝ} (h : Real.exp d ≤ 7/6) : Valid (1/2) (12/5) (-d) := by
  have hh : 6/7 ≤ Real.exp (-d) := by
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    norm_num
    linarith
  constructor <;> linarith

theorem half_bound (hn : F.narrow) {W : ℝ} (hp : 0 ≤ W) (hs : W ≤ 576)
    (hb : Real.exp (fee W) ≤ 7/6) :
    FaceBound F.weight (1/2) (12/5) W 0 (Real.exp (fee W)-1/2) := by
  have hv := valid_half hb
  exact F.guarded_cube hv (by linarith) (by linarith [mul_le_mul_of_nonneg_left hn.2 hp])
    (by linarith [hn.1]) (sub_nonneg.mpr hv.pos.le) le_rfl

theorem full_box (hn : F.narrow) :
    FaceBound F.weight (1/2) (12/5) 576 0 (Real.exp (fee 576)-1/2) :=
  F.half_bound hn (by norm_num) le_rfl (by linarith [main_fee])

theorem main_room : Room (12/5) 576 159 352 := by constructor <;> norm_num

theorem main_penalty : Penalty (1/2) (Real.exp (fee 576)-1/2) 3 (43/20) := by
  constructor <;> linarith [main_fee]

theorem short_cap (hn : F.narrow) (hs : S.card ≤ 159) :
    0 < Zp (1/2) F.weight S ∧ Zp (1/2) F.weight S ≤ (59/100:ℝ)^S.card := by
  have hx : (S.card:ℝ)* (12/5) ≤ 382 := by
    have hh : (S.card:ℝ) ≤ 159 := by exact_mod_cast hs
    linarith
  have hf := F.half_bound hn (W := 382) (by norm_num) (by norm_num) (by linarith [short_fee])
  have hp : 0 ≤ Real.exp (fee 382)-1/2 :=
    sub_nonneg.mpr (by linarith [Real.one_le_exp (show 0 ≤ fee 382 by norm_num [fee,toll])])
  have he := hf.cap (by norm_num) hp hx
  simp only [weight,prod_empty,mul_one] at he
  exact ⟨he.1,he.2.trans (pow_le_pow_left₀ hp (by linarith [short_fee]) _)⟩

end Field

end QXY.Mark
