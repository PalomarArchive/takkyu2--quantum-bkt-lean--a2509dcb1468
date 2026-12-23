module

public import QXY.DeleteClock
public import QXY.CropLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuing the one-sided bound by an averaged deletion estimate and a generating function. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

variable {K H : ℕ} {W α β : ℝ}

variable {D : ℕ}

theorem small_extend (hu : 0 ≤ u) (hf : ∀ A, A.card ≤ K → 0 ≤ Zp u f A)
    (hk : K ≤ H) (ht : ∀ A, A.card ≤ H → takeSmall u f K A ≤ f A)
    (hc : ∀ A, H < A.card → A.card ≤ D →
      u * ∑ i ∈ A, f (A.erase i) ≤ (A.card-(K:ℝ))*f A) (hs : S.card ≤ D) :
    takeSmall u f K S ≤ f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases le_or_gt S.card H with h|h
    · exact ht S h
    have hh : (K:ℝ) < S.card := by exact_mod_cast hk.trans_lt h
    refine le_of_mul_le_mul_left ((delete_sum hu hf S).trans
      ((mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) hu).trans
        (hc S h hs))) (sub_pos.mpr hh)
    exact ih _ (erase_ssubset hi) ((card_le_card (erase_subset ..)).trans hs)

theorem small_tail (hu : 0 ≤ u) (hβ : 0 ≤ β)
    (hf : ∀ A, A.card ≤ K → Zp u f A ≤ β^A.card) (hv : 1 ≤ v) (S : Finset I) :
    takeSmall u f K S ≤ v^K * (u+β/v)^S.card := by
  have hp : 0 < v := by linarith
  have hh := prod_add (s := S) (fun _ => β/v) (fun _ => u)
  rw [add_comm u]
  simp only [prod_const] at hh
  rw [hh,takeSmall_eq,mul_sum]
  refine sum_le_sum fun A ha => ?_
  rw [card_sdiff_of_subset (mem_powerset.mp ha)]
  split
  next he =>
    rw [select,mul_comm _ (u^_),mul_left_comm (v^K)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hk := pow_le_pow_right₀ hv he
    exact (hf _ he).trans ((le_of_eq (show β^A.card = v^A.card*(β/v)^A.card by
      rw [← mul_pow,mul_div_cancel₀ _ hp.ne'])).trans (mul_le_mul_of_nonneg_right hk (by positivity)))
  positivity

end QXY.Mark
