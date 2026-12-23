module

public import QXY.FundRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact propagation of the upper bound beyond the support of the cutoff, at arbitrary intensity. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}

namespace Fund
variable {P : Budget} {H : Fund P}
theorem Box.recurse (h : H.Box F.weight) {p : ℕ → ℝ} (hs : P.K < S.card)
    (hh : (S.card:ℝ)*H.u*p (S.card-1) ≤ (S.card-P.K:ℝ)*p S.card)
    (hi : ∀ i ∈ S, H.cut F (S.erase i) ≤ p (S.card-1)) : H.cut F S ≤ p S.card := by
  have hx := shift_harvest (p:=S.card-(P.K:ℝ)) (S:=S) (u:=H.u) (f:=F.weight) H.blank
    P.complete P.complete (fun _ _ => h.easy) (fun j hj =>
      mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hj) _) (P.complete j).1)
  have h₁ := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul] at h₁
  refine le_of_mul_le_mul_left ?_ (sub_pos.mpr (show (P.K:ℝ) < S.card by exact_mod_cast hs))
  exact hx.trans (le_trans (mul_le_mul_of_nonneg_left h₁ H.blank)
    ((by ring : H.u*(S.card*p (S.card-1)) = S.card*H.u*p (S.card-1)).le.trans hh))

theorem Box.reduce (h : H.Box F.weight)
    {p : ℕ → ℝ} {k : ℕ} (hk : P.K ≤ k) (hs : k ≤ S.card)
    (h₀ : ∀ T ⊆ S, T.card = k → H.cut F T ≤ p k)
    (h₁ : ∀ j > k, (j:ℝ)*H.u*p (j-1) ≤ (j-P.K:ℝ)*p j) : H.cut F S ≤ p S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hs.eq_or_lt with he|he
    · rw [← he]
      exact h₀ _ (Subset.refl _) he.symm
    refine h.recurse (hk.trans_lt he) (h₁ _ he) fun i hi => ?_
    rw [← card_erase_of_mem hi]
    exact ih _ (erase_ssubset hi) (by have := card_erase_add_one hi; omega)
      fun T ht => h₀ _ (ht.trans (erase_subset ..))



def ratio (H : Fund P) (L k : ℕ) := (k.descFactorial P.K:ℝ) * H.u^(k-L) / L.descFactorial P.K

theorem ratio_unit (H : Fund P) {L : ℕ} (hk : P.K ≤ L) : H.ratio L L = 1 := by
  have hp : (0:ℝ) < L.descFactorial P.K := by exact_mod_cast Nat.descFactorial_pos.mpr hk
  rw [ratio,Nat.sub_self,pow_zero,mul_one,div_self hp.ne']

theorem ratio_step (H : Fund P) {L : ℕ} (hk : P.K ≤ L) (k : ℕ) (hl : L < k) :
    (k:ℝ)*H.u*H.ratio L (k-1) ≤ (k-(P.K:ℝ))*H.ratio L k := by
  have he := Nat.succ_descFactorial (k-1) P.K
  rw [Nat.sub_add_cancel (by omega)] at he
  have hv : (k:ℝ)*(↑((k-1).descFactorial P.K):ℝ) =
      ((k:ℝ)-P.K)*↑(k.descFactorial P.K) := by
    rw [← Nat.cast_sub (by omega : P.K ≤ k)]
    exact_mod_cast he.symm
  rw [ratio,ratio,show k-L=k-1-L+1 by omega,pow_succ,← mul_div_assoc,← mul_div_assoc]
  exact le_of_eq (congrArg (· / (L.descFactorial P.K:ℝ)) (by
    linear_combination H.u^(k-1-L+1)*hv))

end Fund

end QXY.Polar
