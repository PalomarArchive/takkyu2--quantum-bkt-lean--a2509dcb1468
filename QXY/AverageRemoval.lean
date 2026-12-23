module

public import QXY.Erasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact discrete deletion bound. The factor is the reciprocal amplitude at the worst reachable height. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {I : Type} {S T : Finset I} {u h x y : ℝ} {i j : I} {t w e : I → ℝ}

variable {F : Mark.Field I} {r : ℝ}


theorem Chronology.avg_pos (a : Chronology F S t e) (hc : 0 ≤ F.c)
    (hx : F.c+F.h*S.card < 1) :
    ∑ i ∈ S, F.weight (S.erase i) ≤
      S.card*Real.exp (-logAmp (F.c+F.h*S.card))*F.weight S := by
  refine (sum_le_sum (fun i hi => a.individual hc hx hi)).trans ?_
  rw [← sum_mul,← mul_sum,mul_comm (S.card:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (total_rebate a.signs hc a.hp hx) (Real.exp_pos _).le)
    (prod_nonneg fun _ _ => Real.sqrt_nonneg _)

theorem Chronology.average (a : Chronology F S t e) (hx : |F.c|+F.h*S.card < 1) :
    ∑ i ∈ S, F.weight (S.erase i) ≤
      S.card*Real.exp (-logAmp (|F.c|+F.h*S.card))*F.weight S := by
  rcases le_total 0 F.c with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    exact a.avg_pos h hx
  rw [abs_of_nonpos h] at hx ⊢
  have ht := a.turn.avg_pos (neg_nonneg.mpr h) hx
  simp only [negative_weight] at ht
  exact ht

theorem Chronology.remove (a : Chronology F S t e) (hR : |F.c|+F.h*S.card ≤ r)
    (hr : r < 1) {k : ℝ} (hk : k ≤ S.card) (hu : 0 ≤ u)
    (hp : (u*S.card)^2 ≤ (S.card-k)^2*(1-r^2)) :
    u * ∑ i ∈ S, F.weight (S.erase i) ≤ (S.card-k)*F.weight S := by
  let z := |F.c|+F.h*S.card
  have hz : 0 ≤ z := add_nonneg (abs_nonneg _) (mul_nonneg F.nn (Nat.cast_nonneg _))
  have hz' : |z| < 1 := by rw [abs_of_nonneg hz]; exact hR.trans_lt hr
  have he : u*S.card ≤ (S.card-k)*Real.exp (logAmp z) := by
    have h₁ := pos_core hz'
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr hk) (Real.exp_pos _).le)
    rw [mul_pow ((S.card:ℝ)-k),Mark.Field.exp_logAmp _ hz',Real.sq_sqrt h₁.le]
    exact hp.trans (mul_le_mul_of_nonneg_left (by nlinarith [show z ≤ r from hR]) (sq_nonneg _))
  have ht : u * (S.card*Real.exp (-logAmp z)) ≤ S.card-k := by
    rwa [← mul_assoc,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (a.average (hR.trans_lt hr)) hu).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (prod_nonneg fun _ _ => Real.sqrt_nonneg _)

theorem Chronology.sub (a : Chronology F S t e) (ht : T ⊆ S) : Chronology F T t e :=
  ⟨a.hp,a.signs.restrict ht,a.ht.mono (by simpa using ht),
    fun i hi j hj => a.early i (ht hi) j (ht hj)⟩

end QXY.Polar
