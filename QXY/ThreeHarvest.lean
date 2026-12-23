module

public import QXY.Account
public import QXY.EarlyCrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-sided comparison with the physical weight for clocks up to the end of the deletion interval. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {F : Mark.Field I} {S T : Finset I} {e t : I → ℝ}

def cut (F : Mark.Field I) := harvest (1/2) F.weight factor

theorem Calibrated.lower (h : Calibrated F) (S : Finset I) :
    (1-debt S.card 0)*F.weight S ≤ cut F S :=
  (mul_le_mul_of_nonneg_right (le_max_right ..) (F.nonnegative S)).trans
    (account.lower (h.box.earned S))

theorem Calibrated.prepared (h : Calibrated F) (a : Chronology F S t e) :
    threePlan.Prepared (1/2) F.weight S := by
  refine ⟨by norm_num,F.nonnegative,?_,fun _ _ => h.box.easy,?_⟩
  · intro A B _ hd hv
    change 3*A.card+B.card ≤ 372 at hv
    apply (FaceBound.pos h.box hd _).le
    rw [mul_comm]
    exact_mod_cast hv
  intro T ht hl hh
  exact threeBand.remove (a.sub ht) h.1 h.2 hl.le hh

theorem Calibrated.pays (h : Calibrated F) (a : Chronology F S t e) (hs : S.card ≤ 870) :
    cut F S ≤ F.weight S :=
  threePlan.upper_bound (h.prepared a) hs

theorem Calibrated.recurse (h : Calibrated F) {p : ℕ → ℝ} (hs : 122 < S.card)
    (hh : (S.card:ℝ)*(1/2)*p (S.card-1) ≤ (S.card-122:ℝ)*p S.card)
    (hi : ∀ i ∈ S, cut F (S.erase i) ≤ p (S.card-1)) : cut F S ≤ p S.card := by
  have hx := shift_harvest (p:=S.card-(122:ℝ)) (S:=S) (u:=1/2) (f:=F.weight) (by norm_num)
    factor_bound factor_bound (fun _ _ => h.box.easy) (fun j hj =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hj) _) (factor_bound j).1)
  have h₁ := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul] at h₁
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr (show (122:ℝ) < S.card by exact_mod_cast hs))
  exact hx.trans (le_trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    ((by ring : (1/2:ℝ)*(S.card*p (S.card-1)) = S.card*(1/2)*p (S.card-1)).le.trans hh))

theorem Calibrated.reduce (h : Calibrated F)
    {p : ℕ → ℝ} {k : ℕ} (hk : 122 ≤ k) (hs : k ≤ S.card)
    (h₀ : ∀ T ⊆ S, T.card = k → cut F T ≤ p k)
    (h₁ : ∀ j > k, (j:ℝ)*(1/2)*p (j-1) ≤ (j-122:ℝ)*p j) : cut F S ≤ p S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hs.eq_or_lt with he|he
    · rw [← he]
      exact h₀ _ (Subset.refl _) he.symm
    refine h.recurse (hk.trans_lt he) (h₁ _ he) fun i hi => ?_
    rw [← card_erase_of_mem hi]
    exact ih _ (erase_ssubset hi) (by have := card_erase_add_one hi; omega)
      fun T ht => h₀ _ (ht.trans (erase_subset ..))

end QXY.Polar
