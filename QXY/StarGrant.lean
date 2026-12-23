module

public import QXY.StarTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint shortage bound with the area and the number of sites left arbitrary. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough

variable {m n : ℕ} {c : ℝ}

def starChecks (hm : Ample m) (ht : 1 ≤ span m+c) :
    Catalogue (span m) c 22 (shortage (m := m) (n := n)) Check where
  g := feeAt
  b _ := Option.isNone
  loc := fee_loc
  nn := fee_nn
  earns x σ τ w h := by
    rcases h with h|h|h
    · refine ⟨none,?_⟩
      simpa [spent,doubled,readingCost,feeAt] using outside_measure hm ht h
    · unfold Crowded at h
      push Not at h
      obtain ⟨v,hv,hh⟩ := h
      let a : ↥(near x) := ⟨v,mem_near.mpr hv⟩
      exact ⟨some (some a),earn_clock a hh⟩
    exact ⟨some none,earn_star h⟩

theorem check_count (S : Finset (Site n)) : Fintype.card (Chooses S Check) ≤ 10^S.card := by
  unfold Chooses
  rw [Fintype.card_pi]
  refine (prod_le_prod (g := fun _ => 10) (fun x _ => ?_)).trans_eq ?_
  · change Fintype.card (Option (Option ↥(near x.val))) ≤ 10
    rw [Fintype.card_option,Fintype.card_option,Fintype.card_coe]
    have := near_card x.val; omega
  rw [prod_const,card_univ,Fintype.card_coe]

def shortTest (E : Background m n) (x : Site n) : Test E :=
  fun i w => shortage x (E.first i) (E.last i) w

theorem star_grant (hn : Even (side n)) (hm : Ample m) (hc : 0 ≤ c) (ht : 1 ≤ span m+c) :
    Grant (span m) 1 (exterior m n hc) (shortTest (exterior m n hc)) := by
  intro S hs
  rw [amount_eq (span_pos m).le hc,mul_one]
  have hh := (starChecks hm ht).joint hn (span_pos _) hc ht S
  have he : 10*Real.exp (-22) < budget := by
    have := exp_bound (k := 31) (v := 22) (by norm_num)
    unfold budget; linarith
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ he (by positivity) (card_pos.mpr hs).ne') (part_pos ..))
  rw [mul_pow,Real.exp_neg,inv_pow,← Real.exp_nat_mul,mul_comm _ (_⁻¹),mul_assoc,
    le_inv_mul_iff₀ (Real.exp_pos _)]
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast check_count S) (part_pos ..).le)

end QXY.Mark
