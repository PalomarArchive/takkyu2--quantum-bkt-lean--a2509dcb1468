module

public import QXY.SpaceGranted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An additive estimate of the total discarded proportion at a vertex. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

theorem remainder_sum {I : Type} (S : Finset I) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, f i ≤ 1) :
    1-∏ i ∈ S, f i ≤ ∑ i ∈ S, (1-f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hh := prod_le_one₀ (s:=S) (fun a _ => hf a) (fun a _ => hg a)
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (hg i)) (sub_nonneg.mpr hh)]

theorem charge_nn (j : ℕ) : 0 ≤ charge j := by unfold charge; positivity

theorem charge_mono (h : j ≤ k) : charge j ≤ charge k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)

theorem charge_pair (s : Frame n d) (a : Arc n) :
    charge (netCount (groupSlots n d (tone s clear) a.1)).natAbs ≤
      charge (nAt s a) + charge (nAt s (rev a)) := by
  have he := index_le s a clear
  have hh := index_le s (rev a) clear
  have hv : (netCount (groupSlots n d (tone s clear) a.1)).natAbs ≤ nAt s a ∨
      (netCount (groupSlots n d (tone s clear) a.1)).natAbs ≤ nAt s (rev a) := by
    rcases a with ⟨e,b⟩
    cases b <;> simp only [netCount,groupSlots,Equiv.coe_fn_mk,tone,rev,Bool.not_true,
      Bool.not_false] at * <;> omega
  rcases hv with hv|hv
  · exact (charge_mono hv).trans (le_add_of_nonneg_right (charge_nn _))
  exact (charge_mono hv).trans (le_add_of_nonneg_left (charge_nn _))

theorem missed_grants (h : Stable σ τ x (book s)) (hu : deficit σ τ x (book s) < 1) :
    1 - grants σ τ x s ≤ fees x (book s) := by
  rw [grants,bit_true (stable_open h hu),one_mul,fees]
  simp only [frequency_eq]
  rw [count_pair,show (4/50000000:ℝ) = ∑ _a ∈ half x true, (1/50000000:ℝ)
    by rw [sum_const,half_card,nsmul_eq_mul]; norm_num,← sum_add_distrib]
  apply (remainder_sum _ _ (fun _ => Mosaic.offer_nn ..) (fun _ => Mosaic.offer_le ..)).trans
  refine sum_le_sum fun a ha => ?_
  have hf := le_trans (le_max_right ..) (offer_earned (h.accept ha))
  change 1 - (1/50000000 + charge _) ≤ _ at hf
  linarith only [hf,charge_pair s a]

end QXY.Weave
