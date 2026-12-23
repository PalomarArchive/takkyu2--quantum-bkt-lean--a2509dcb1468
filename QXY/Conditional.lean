module

public import QXY.Ticket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A failed group contributes a single independent coin. A nonisolated point needs an earlier separated pair. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ} {H : History n} {x c : Site n} {Q : List (Request n)}

theorem remain_insert {X F : Finset (Site n)} {y : Site n} (h : radius j < dist c y) :
    y ∈ remain j X (insert c F) ↔ y ∈ remain j X F := by
  simp only [remain,mem_filter,mem_insert]
  refine and_congr_right fun _ => ⟨fun h₁ z hz he => ?_,fun h₁ z hz he => .inr (h₁ z hz he)⟩
  rcases h₁ z hz he with rfl|h₂
  · omega
  exact h₂

theorem later_unchanged (hc : dist c x ≤ radius j)
    (h : ∀ a ∈ Q, apart (j+1,x) a) (F : Finset (Site n)) :
    request (extend H j (insert c F)) Q = request (extend H j F) Q := by
  unfold request
  congr 1
  apply List.map_congr_left
  intro a ha
  have hl := h a ha
  have := dist_tri x c a.2
  rw [dist_symm x c] at this
  have := margin j
  unfold apart at hl
  simp only [reach_succ] at hl
  have he : radius j < dist c a.2 := by omega
  unfold seen extend
  split
  · rfl
  rw [remain_insert he]

theorem ticket_nn (j : ℕ) (H : History n) (a : Request n) : 0 ≤ ticket j H a := by
  unfold ticket
  split
  · exact off_nn ..
  exact bit_nn _

theorem conditional_site (hh : Nest j H) (h : ∀ a ∈ Q, apart (j+1,x) a) :
    roll (leaders j (H j)).toList (fun F => request (extend H j F) ((j+1,x)::Q)) ≤
    offspring j H x *
      roll (leaders j (H j)).toList (fun F => request (extend H j F) Q) := by
  let E := roll (leaders j (H j)).toList
  let r := fun F => request (extend H j F) Q
  have hn : ∀ F, 0 ≤ r F := fun _ => req_nn ..
  change E (fun F => seen (extend H j F) (j+1,x) * r F) ≤ offspring j H x * E r
  by_cases hx : x ∈ H j
  · by_cases hv : vacant j (H j) x
    · obtain ⟨c,hc,hd⟩ := cover_vacant hx hv
      have ht : E (fun F => bit (c ∈ F)*r F) = rare * E r :=
        roll_hit (nodup_toList _) (mem_toList.mpr hc) (fun F => later_unchanged hd h F)
      have hk : rare ≤ offspring j H x := by
        refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => mul_nonneg (bit_nn _) (bit_nn _))
        simp [seen,bit,hx]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (E.nonneg hn))
      rw [← ht]
      refine E.mono fun F => mul_le_mul_of_nonneg_right (bit_mono ?_) (hn _)
      intro hu
      change x ∈ extend H j F (j+1) at hu
      rw [extend_new] at hu
      exact (mem_filter.mp hu).2 c hc hd
    rw [← E.scale]
    exact E.mono fun F => mul_le_mul_of_nonneg_right
      ((bit_le _).trans (pair_alternative H hh hx hv)) (hn _)
  rw [← E.scale]
  refine E.mono fun F => mul_le_mul_of_nonneg_right ?_ (hn _)
  have hz : x ∉ extend H j F (j+1) := by
    rw [extend_new]
    exact fun h₁ => hx (remain_sub j (H j) F h₁)
  change bit (x ∈ extend H j F (j+1)) ≤ _
  rw [bit_false hz]
  exact off_nn ..

def Valid (j : ℕ) (Q : List (Request n)) :=
  Q.Pairwise apart ∧ ∀ a ∈ Q, a.1 ≤ j

theorem conditional_all (hh : Nest j H) (h : Valid (j+1) Q) :
    roll (leaders j (H j)).toList (fun F => request (extend H j F) Q) ≤
    bundle j H Q := by
  induction Q with
  | nil => simp only [req_nil,Mean.const,bundle_nil,le_refl]
  | cons a Q ih =>
    obtain ⟨hl,hp⟩ := List.pairwise_cons.mp h.1
    have ht := ih ⟨hp,fun b hb => h.2 b (List.mem_cons_of_mem _ hb)⟩
    rw [bundle_cons]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (ticket_nn j H a))
    rcases a with ⟨i,x⟩
    have hi : i ≤ j+1 := h.2 (i,x) (List.mem_cons_self ..)
    rcases hi.eq_or_lt with hi|hi
    · subst i
      rw [ticket,ite_eq_left rfl]
      exact conditional_site hh hl
    simp only [req_cons,ticket,hi.ne,ite_false]
    apply le_of_eq
    rw [← Mean.scale]
    refine Mean.congr _ fun F => ?_
    simp only [seen,extend_old H F (show i ≤ j by omega)]

end QXY.Ray
