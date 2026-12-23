module

public import QXY.Guarantee
public import QXY.BasicBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from a joint defect bound to a lower bound on nonzero winding. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

section
variable {X : Type} [DecidableEq X] {A : Mean (Finset X)} {p : ℝ}

theorem with_added (q : Chance) (h : Tame A p) (s t : Finset X) (hd : Disjoint s t) :
    A (fun B => bit (s ⊆ B) * ∏ y ∈ t, (bit (y ∈ B) + q.prob)) ≤
      p^s.card * (p+q.prob)^t.card := by
  induction t using Finset.induction_on generalizing s with
  | empty => simpa using h s
  | @insert x t hx ih =>
    obtain ⟨he,hd⟩ := disjoint_insert_right.mp hd
    have h₁ := ih (insert x s) (disjoint_insert_left.mpr ⟨hx,hd⟩)
    have h₂ := mul_le_mul_of_nonneg_left (ih s hd) q.lo
    have h₃ : ∀ B : Finset X, bit (s ⊆ B) * (∏ y ∈ insert x t, (bit (y ∈ B)+q.prob)) =
        bit (insert x s ⊆ B) * ∏ y ∈ t, (bit (y ∈ B)+q.prob) +
        q.prob * (bit (s ⊆ B) * ∏ y ∈ t, (bit (y ∈ B)+q.prob)) := by
      intro B
      rw [prod_insert hx,insert_subset_iff,bit_and]
      ring
    simp only [h₃,Mean.add,Mean.scale]
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [card_insert_of_notMem he, card_insert_of_notMem hx, pow_succ,pow_succ]
    ring

def added (q : Chance) [Fintype X] (A : Mean (Finset X)) :=
  A.bind fun B => (coins q (univ : Finset X).toList).map (fun F => B ∪ F)

theorem tame_added (q : Chance) [Fintype X] (h : Tame A p) : Tame (added q A) (p+q.prob) := by
  intro s
  have h₁ := with_added q h ∅ s (by simp)
  simp only [empty_subset,bit_true,one_mul,card_empty,pow_zero] at h₁
  refine le_trans ?_ h₁
  exact A.mono (f := fun B => coins q (univ : Finset X).toList (fun F => bit (s ⊆ B ∪ F)))
    fun B => coins_union q (nodup_toList _) (by simp) B


end

variable {n a : ℕ} {i : Scale} {C : Ground n → Prop} {g p p' : ℝ} {z : Chance}

def Goal (C : Ground n → Prop) (g p : ℝ) :=
  ∃ P, Credit n g p P ∧ ∀ M, C M → ∀ B u,
    Density M.w u → BoundaryOne B u →
    P B * massOf M.w u ≤ 2 * ∑' x, M.w x * u x * bit (M.W x ≠ 0)

theorem to_event {M : Ground n} {u : Stream n → ℝ} {p : ℝ}
    (ha : Density M.w u) (hp : p ≤ 1)
    (h : p * count M.w M.W u 0 ≤ score M.w M.W u) :
    p * massOf M.w u ≤ 2 * ∑' x, M.w x * u x * bit (M.W x ≠ 0) := by
  have ht := count_total M.pos ha M.W
  have h₁ := score_nn M.pos ha M.W
  have h₂ := mul_le_of_le_one_left (show 0 ≤ massOf M.w u - count M.w M.W u 0 by linarith) hp
  refine le_trans (b := 2*(massOf M.w u-count M.w M.W u 0)) (by linarith)
    (le_of_eq (congrArg (fun y : ℝ => 2*y) ?_))
  rw [count,massOf,massOf,← ha.total.tsum_sub (slice_density ha M.W 0).total]
  exact tsum_congr fun x => by by_cases h : M.W x = 0 <;> simp [h,slice,bit]

theorem start_law (hr : i.r = a+1) (hi : i.D = 1) (hb : i.B = 0)
    (pay : ∀ M, C M → Pays M 4 z) (hp : 0 ≤ p) (hp' : p + z.prob ≤ p')
    (h : Guarantee a C g p' i) : Goal C g p := by
  obtain ⟨P,hP,h⟩ := h
  let L := (univ : Finset (Site n)).toList
  let Q := fun B : Finset (Site n) => coins z L (fun F => P (B ∪ F))
  have hQ : Credit n g p Q := by
    refine ⟨fun B => ⟨(coins z L).nonneg fun F => (hP.1 (B ∪ F)).1,?_⟩,?_⟩
    · exact ((coins z L).mono (f := fun F => P (B ∪ F)) (g := fun _ => 1)
        (fun F => (hP.1 (B ∪ F)).2)).trans_eq (Mean.const _ _)
    intro A ha
    exact hP.2 _ (Tame_up (tame_added z ha) (add_nonneg hp z.lo) hp')
  refine ⟨Q,hQ,fun M hM B u hu hv => to_event hu (hQ.1 B).2 ?_⟩
  obtain ⟨s,hs⟩ := quiet_first n a i hi hb
  have hk (X : Finset (Site n)) : Can M (pins X 1) (P X) := by
    refine (h M hM s X).weaken fun f _ hf => ?_
    simpa only [hr,Nat.add_sub_cancel_left] using hf.2
  obtain ⟨_,_,hc⟩ := bootOne (pay M hM) L (nodup_toList _) B P hk
  refine hc u hu fun f hf _ ht => hv f hf ?_ (fun c hy => (ht.1 c hy).1)
  intro x
  exact whole_lift hf (ht.2 (project n x) (by simp [L])).2 rfl

end QXY.Rough
