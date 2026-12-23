module

public import QXY.Bundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint upper tails alone suffice. The probability of any mark surviving tends to zero on the chosen squares. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ} {A : Law n} {Q : List (Request n)}

theorem separate_nodup (h : Q.Pairwise apart) : (Q.map Prod.snd).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  refine h.imp ?_
  intro x y he hx
  unfold apart at he
  rw [hx,dist_self] at he
  omega

theorem init_joint (X : Finset (Site n)) (Q : List (Request n)) :
    request (fun _ => X) Q = bit ((Q.map Prod.snd).toFinset ⊆ X) := by
  induction Q with
  | nil => simp [bit]
  | cons x Q ih =>
    rw [req_cons,ih,List.map_cons,List.toFinset_cons,insert_subset_iff,bit_and]
    rfl

theorem start_price (h : ∀ a ∈ Q, a.1 ≤ 0) :
    payment Q = price 0 ^ Q.length := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    rw [pay_cons,Nat.eq_zero_of_le_zero (h a (List.mem_cons_self ..)),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),List.length_cons,pow_succ']

theorem paid_zero (ha : Tame A rare) : Paid 0 (walk (expanded A) 0) := by
  intro Q hv
  rw [walk_zero,start_price hv.2]
  simp only [init_joint]
  refine le_trans (ha.expand _) ?_
  rw [List.toFinset_card_of_nodup (separate_nodup hv.1),List.length_map]
  exact pow_le_pow_left₀ (add_nonneg rare_pos.le rare_pos.le) price_zero _

theorem next_paid (h : Paid j (walk A j)) : Paid (j+1) (walk A (j+1)) := by
  intro Q hQ
  rw [walk_next]
  refine (walk_support A j (fun _ hn => conditional_all hn hQ)).trans ?_
  have hv : Queues j Q [] := ⟨hQ,⟨by simp,by simp⟩,by simp⟩
  simpa only [req_nil,pay_nil,mul_one] using redeem h hv

theorem all_paid (ha : Tame A rare) (j : ℕ) : Paid j (walk (expanded A) j) := by
  induction j with
  | zero => exact paid_zero ha
  | succ j h => exact next_paid h

theorem empty_deficit (X : Finset (Site n)) :
    1 - bit (X = ∅) ≤ ∑ x : Site n, bit (x ∈ X) := by
  by_cases h : X = ∅
  · rw [bit_true h,sub_self]
    exact sum_nonneg fun _ _ => bit_nn _
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
  refine le_trans ?_ (single_le_sum (f := fun y => bit (y ∈ X))
    (fun _ _ => bit_nn _) (mem_univ x))
  rw [bit_false h,bit_true hx,sub_zero]

theorem probability_left (ha : Tame A rare) (j : ℕ) :
    1 - A (success j) ≤ (Fintype.card (Site n):ℝ)*price j := by
  let E := walk (expanded A) j
  have hh : E (fun H => bit (H j = ∅)) = A (success j) := by
    have hc := walk_completion (expanded A) j 0
    rw [zero_add,walk_zero] at hc
    exact hc
  have ht : ∀ x : Site n, E (fun H => bit (x ∈ H j)) ≤ price j := by
    intro x
    have h := all_paid ha j [(j,x)] ⟨List.pairwise_singleton ..,by simp⟩
    simpa only [req_cons,pay_cons,req_nil,pay_nil,mul_one,seen] using h
  have hg := E.mono (f := fun H => 1 - bit (H j = ∅))
    (g := fun H => ∑ x : Site n, bit (x ∈ H j)) (fun H => empty_deficit _)
  rw [E.sub,E.const,hh,E.total (fun x H => bit (x ∈ H j))] at hg
  exact hg.trans ((sum_le_sum (fun x _ => ht x)).trans_eq (by simp))

theorem succeeds {k : ℕ} (A : Law (sample k)) (ha : Tame A rare) :
    1/2 ≤ A (success k) := by linarith [probability_left ha k,total_price k]

end QXY.Ray
