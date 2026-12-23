module

public import QXY.Stars
public import QXY.Coins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint moment estimate with non-overlapping pairs in each merging step. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {X : Type} [Fintype X] (G : X → X → Prop) (q : Chance)

def candidates (x : X) := univ.filter (G x)

def own (S D A : Finset X) (x : X) :=
  ∃ y ∈ A, y ∉ D ∧ G x y ∧ ∀ z ∈ S, G z y → z = x

def asks (S D A : Finset X) :=
  bit (D ⊆ A) * ∏ x ∈ S, (bit (own G S D A x) + q.prob)

omit [Fintype X] in
theorem asks_nn (S D A : Finset X) : 0 ≤ asks G q S D A :=
  mul_nonneg (bit_nn _) (prod_nonneg (fun _ _ => add_nonneg (bit_nn _) q.lo))

theorem asks_insert {S D : Finset X} {x : X} (hx : x ∉ S) (A : Finset X) :
    asks G q (insert x S) D A ≤
      q.prob * asks G q S D A + ∑ y ∈ (candidates G x) \ D, asks G q S (insert y D) A := by
  let f (y : X) := bit (own G (insert x S) D A y)
  let v := bit (D ⊆ A) * ∏ z ∈ S, (f z + q.prob)
  have hv : v ≤ asks G q S D A := by
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun _ _ => add_nonneg (bit_nn _) q.lo) (fun z _ => add_le_add_left (bit_mono ?_) _)) (bit_nn _)
    rintro ⟨y,hy,hd,he,hu⟩
    exact ⟨y,hy,hd,he,fun z hz => hu z (mem_insert_of_mem hz)⟩
  have hh : asks G q (insert x S) D A = q.prob * v + f x * v := by
    unfold asks
    rw [prod_insert hx]
    unfold v f
    ring
  rw [hh]
  refine add_le_add (mul_le_mul_of_nonneg_left hv q.lo) ?_
  by_cases h : own G (insert x S) D A x
  · rw [show f x = 1 from bit_true h,one_mul]
    obtain ⟨y,hy,hd,he,hu⟩ := h
    refine le_trans ?_ (single_le_sum (f := fun z => asks G q S (insert z D) A)
      (fun _ _ => asks_nn ..) (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ y,he⟩,hd⟩))
    rw [asks,insert_subset_iff,and_iff_right hy]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun _ _ => add_nonneg (bit_nn _) q.lo) (fun z hz => add_le_add_left (bit_mono ?_) _)) (bit_nn _)
    rintro ⟨u,hm,hm',hg,ha⟩
    have hne : u ≠ y := by
      intro huv
      exact hx ((hu z (mem_insert_of_mem hz) (huv ▸ hg)) ▸ hz)
    exact ⟨u,hm,by simp [hne,hm'],hg,fun w hw => ha w (mem_insert_of_mem hw)⟩
  rw [show f x = 0 from bit_false h,zero_mul]
  exact sum_nonneg fun _ _ => asks_nn ..

variable {p : ℝ} {A : Mean (Finset X)}

theorem asks_bound (hp : 0 ≤ p) (ha : Tame A p) (d : ℕ)
    (hd : ∀ x, (candidates G x).card ≤ d) (S D : Finset X) :
    A (asks G q S D) ≤ (q.prob + d*p)^S.card * p^D.card := by
  induction S using Finset.induction_on generalizing D with
  | empty =>
    unfold asks
    simpa only [prod_empty,mul_one,card_empty,pow_zero,one_mul] using ha D
  | @insert x S hx ih =>
    refine (A.mono (asks_insert G q (D := D) hx)).trans ?_
    rw [A.add,A.scale,A.total (fun y => asks G q S (insert y D))]
    have hb := add_nonneg q.lo (mul_nonneg (Nat.cast_nonneg d) hp)
    have hs : ((candidates G x) \ D).card ≤ d := (card_le_card sdiff_subset).trans (hd x)
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih D) q.lo)
      (sum_le_sum (s := (candidates G x) \ D) (g := fun _ => (q.prob+d*p)^S.card * p^(D.card+1))
        (fun y hy => by simpa only [card_insert_of_notMem (mem_sdiff.mp hy).2] using ih (insert y D)))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_insert_of_notMem hx]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hs : (_:ℝ) ≤ d) (by positivity))).trans_eq ?_
    ring

end QXY.Rough
