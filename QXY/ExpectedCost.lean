module

public import QXY.Earned
public import QXY.Sparse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A summable cost bound from the one-site marginals of the exploration tree. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n j : ℕ} {P : Stream n} {B : ℝ} {A : Law n} {w : Site n → ℝ}

theorem local_total (hw : ∀ x, 0 ≤ w x) (j : ℕ) :
    ∑ c, localSum w j c ≤ area j * ∑ x, w x := by
  simp only [localSum,disk,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp_rw [dist_symm _ x]
  rw [← sum_filter (fun c => dist x c ≤ 25*radius j) (fun _ => w x),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (area_bound x j) (hw x)

theorem marginal (ha : Tame A rare) (j : ℕ) (x : Site n) :
    walk (expanded A) j (fun H => bit (x ∈ H j)) ≤ price j := by
  have h := all_paid ha j [(j,x)] ⟨List.pairwise_singleton ..,by simp⟩
  simpa only [req_cons,pay_cons,req_nil,pay_nil,mul_one,seen] using h

theorem mean_sum (ha : Tame A rare) (j : ℕ) (hw : ∀ x, 0 ≤ w x) :
    walk (expanded A) j (fun H => ∑ c ∈ H j, w c) ≤ price j * ∑ c, w c := by
  let E := walk (expanded A) j
  have e (X : Finset (Site n)) : ∑ c ∈ X, w c = ∑ c, bit (c ∈ X) * w c := by
    simp [bit,ite_mul]
  conv_lhs => arg 2; ext H; rw [e]
  rw [E.total (fun c H => bit (c ∈ H j)*w c),mul_sum]
  exact sum_le_sum fun c _ => by
    rw [E.scale_right]
    exact mul_le_mul_of_nonneg_right (marginal ha j c) (hw c)

def overhead (j : ℕ) : ℝ := (2^(5+j):ℝ)⁻¹

theorem oh_pos (j : ℕ) : 0 < overhead j := by unfold overhead; positivity

theorem oh_split (j : ℕ) : overhead (j+1) + overhead (j+1) = overhead j := by
  rw [← two_mul,overhead,overhead,← Nat.add_assoc,pow_succ]
  field_simp

theorem overhead_bound (j : ℕ) :
    6*area j*growth j*area j*price j ≤ overhead j := by
  have ea : area j = (2:ℝ)^((6+(12+12*j))*2) := by
    unfold area radius
    push_cast
    rw [pow_mul,pow_add _ 6]
    norm_num
  have eg : growth j = (2:ℝ)^(6*(j+1)*2) := by
    rw [pow_mul,pow_mul]
    unfold growth
    norm_num
  have he : 6*area j*growth j*area j ≤ (2:ℝ)^3*area j*growth j*area j := by
    rw [ea,eg]
    gcongr
    norm_num
  refine (mul_le_mul_of_nonneg_right he (price_pos j).le).trans ?_
  rw [ea,eg,price,overhead,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  exact pow_two_bound (by omega)

theorem mean_charge (T : Trial P B) (ha : Tame A rare) (j : ℕ) :
    walk (expanded A) j (fun H => charge T.weight j (H j) / B) ≤ overhead j := by
  let E := walk (expanded A) j
  have h₁ := area_one j
  have h₂ := growth_one j
  have h₃ := price_pos j
  simp only [div_eq_mul_inv]
  rw [E.scale_right,← div_eq_mul_inv,div_le_iff₀ T.pos]
  refine (mean_sum ha j (w:=fun c => 2*area j*(growth j*localSum T.weight j c))
    (fun c => mul_nonneg (by positivity) (mul_nonneg (by positivity) (local_nn T.w_nn _ _)))).trans ?_
  rw [← mul_sum,← mul_sum]
  have hh := (local_total T.w_nn j).trans (mul_le_mul_of_nonneg_left T.mass (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (overhead_bound j) T.pos.le)
  calc
    _ ≤ price j * (2*area j*(growth j*(area j * (3*B)))) := by gcongr
    _ = _ := by ring

end QXY.Dipole
