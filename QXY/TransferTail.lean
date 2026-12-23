module

public import QXY.ExtraCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After dropping the physical weight, propagate only a falling-factorial ratio. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}
variable {panel : Panel} {b₀ j₀ n₀ l₀ : ℕ}
namespace Book
variable {B₀ : Book} (R₀ : Book)


def bound (k : ℕ) := (k.descFactorial R₀.depth:ℝ)*(59/100)^(k-125)/(125:ℕ).descFactorial R₀.depth

theorem bound_nn (k : ℕ) : 0 ≤ R₀.bound k := by unfold bound; positivity

theorem bound_start (hc : R₀.Certified) : R₀.bound 125 = 1 := by
  have h := hc.size
  have hp : (0:ℝ) < (125:ℕ).descFactorial R₀.depth := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show R₀.depth ≤ 125 by omega)
  rw [bound,Nat.sub_self,pow_zero,mul_one,div_self hp.ne']

theorem bound_step (hk : 125 ≤ k₀) (hc : R₀.Certified) :
    ((k₀:ℝ)+1)* (59/100)*R₀.bound k₀ =
      (↑(k₀+1:ℕ)-(R₀.depth:ℝ))*R₀.bound (k₀+1) := by
  have hl := hc.size
  have he := Nat.succ_descFactorial k₀ R₀.depth
  have hv : ((k₀:ℝ)+1)*(k₀.descFactorial R₀.depth:ℝ) =
      (↑(k₀+1:ℕ)-(R₀.depth:ℝ))*↑((k₀+1).descFactorial R₀.depth) := by
    rw [← Nat.cast_sub (by omega : R₀.depth ≤ k₀+1)]
    exact_mod_cast he.symm
  rw [bound,bound,show k₀+1-125=k₀-125+1 by omega,pow_succ]
  rw [← mul_div_assoc _ _ (↑((125:ℕ).descFactorial R₀.depth):ℝ),← mul_div_assoc _ _ (↑((125:ℕ).descFactorial R₀.depth):ℝ)]
  apply le_antisymm <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
    linarith only [congrArg (fun y : ℝ => y*(59/100)^(k₀-125)) hv]

theorem bound_decreases (hk : 200 ≤ k₀) (hc : R₀.Certified) :
    R₀.bound (k₀+1) ≤ R₀.bound k₀ := by
  have hl : (R₀.depth:ℝ) ≤ 60 := by exact_mod_cast hc.size
  have hm : (200:ℝ) ≤ k₀ := by exact_mod_cast hk
  have hx : (0:ℝ) < ↑(k₀+1:ℕ)-R₀.depth := by push_cast; linarith
  apply le_of_mul_le_mul_left _ hx
  rw [← R₀.bound_step (by omega) hc]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (R₀.bound_nn _)

theorem transfer (hc : R₀.Certified) (ht : Chronology F S t e) (hb : R₀.AtLevel F)
    (hl : 125 ≤ R₀.long) (hs : 125 ≤ S.card) :
    R₀.payout F S ≤ R₀.bound S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hs.eq_or_lt with he|he
    · rw [← he,R₀.bound_start hc]
      exact (hc.cap ht hb (he ▸ hl)).trans (prod_le_one₀ (fun _ _ => sqrt_nonneg _) fun i _ =>
        sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg (F.atHop i S)]⟩)
    have hk : 0 < (S.card:ℝ)-R₀.depth :=
      sub_pos.mpr (by have h := hc.size; exact_mod_cast (show R₀.depth < S.card by omega))
    have hh (i : I) (hi : i ∈ S) : R₀.payout F (S.erase i) ≤ R₀.bound (S.card-1) := by
      rw [← card_erase_of_mem hi]
      exact ih _ (erase_ssubset hi) (ht.sub (erase_subset ..)) (by
        rw [card_erase_of_mem hi]; omega)
    apply le_of_mul_le_mul_left _ hk
    refine (hc.shift ht hb).trans ((mul_le_mul_of_nonneg_left (sum_le_sum hh)
      (by norm_num : (0:ℝ) ≤ 59/100)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    have hv := R₀.bound_step (by omega : 125 ≤ S.card-1) hc
    rw [← Nat.cast_add_one,Nat.sub_add_cancel (by omega)] at hv
    linarith only [hv]

end Book

end QXY.Cascade
