module

public import QXY.MomentAttach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise Taylor bounds in each degree for a signed law on subsets. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

variable {J : Type} {U : Finset J} {q : J → ℝ} {X : J → I → ℝ} {M : ℝ}
variable {F : Mark.Field I} {t : I → ℝ}
variable {Y : J → Finset I} {R a : ℝ}

structure SliceTest (F : Mark.Field I) (S : Finset I) (i : I)
    (U : Finset J) (q : J → ℝ) (Y : J → Finset I) (w : I → ℝ) (M R : ℝ) : Prop where
  site : i ∈ S
  law : ∃ t e, Chronology F S t e
  support : ∀ A ∈ U, Y A ⊆ S
  miss : ∀ A ∈ U, i ∉ Y A
  nn : 0 ≤ M
  ge : ∀ j, 1 ≤ w j
  bound : F.h * ∑ j ∈ S, w j ≤ R
  moments : MomentTest U q (fun A => seen (insert i (Y A))) S w M

namespace SliceTest

variable (h : SliceTest F S i U q Y w M R)
include h

theorem size : F.h * S.card ≤ R := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ F.nn) h.bound
  simpa using sum_le_sum (s:=S) (f:=fun _ => (1:ℝ)) (fun j _ => h.ge j)

theorem width : 0 ≤ R := (mul_nonneg F.nn (Nat.cast_nonneg _)).trans h.size

theorem degree_bound (hm : 2 ≤ m) :
    |avg U q (fun A => deltaOn (degree F m) i (Y A))| ≤
      R^(m+1)*(M*tariff (m+1)) := by
  obtain ⟨t,e,ht⟩ := h.law
  have hp (j) : 0 < w j := zero_lt_one.trans_le (h.ge j)
  have hg := h.moments.sweep (unit_clock ht) h.site (fun A _ => bit_true (mem_insert_self ..))
    hp hm h.nn
  rw [power_delta ht.hp h.site h.support h.miss,abs_mul,abs_of_pos (pow_pos ht.hp _)]
  refine le_trans (mul_le_mul_of_nonneg_left hg (pow_pos ht.hp _).le) ?_
  rw [← mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg F.nn
    (sum_nonneg fun j _ => (hp j).le)) h.bound _) (mul_nonneg h.nn ?_)
  unfold tariff; positivity

theorem sweep_range (ht : T ⊆ S) (j : I) : |swing F j T| ≤ R := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun k _ => F.abs j k).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card ht) F.nn) h.size

end SliceTest

end QXY.Cascade
