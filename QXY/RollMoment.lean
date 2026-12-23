module

public import QXY.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent failures at chosen centers and joint tail bounds for the initial marks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {X : Type}

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_true {p : Prop} (h : p) : bit p = 1 := ite_eq_left h
theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := ite_eq_right h
theorem bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num
theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · rw [bit_true hp,bit_true (h hp)]
  rw [bit_false hp]; exact bit_nn _
theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases h : p
  · simp [bit,h]
  simp [bit,h]

def Tame (A : Mean (Finset X)) (q : ℝ) := ∀ s : Finset X, A (fun B => bit (s ⊆ B)) ≤ q^s.card

theorem bit_subset (s B : Finset X) : bit (s ⊆ B) = ∏ x ∈ s, bit (x ∈ B) := by
  induction s using Finset.induction_on with
  | empty => simp [bit]
  | @insert x s hx ih =>
    rw [prod_insert hx,← ih,insert_subset_iff,bit_and]

variable [DecidableEq X] {L : List X} {x : X}

theorem roll_hit (hn : L.Nodup) (hx : x ∈ L)
    {f : Finset X → ℝ} (hf : ∀ S, f (insert x S) = f S) :
    roll L (fun S => bit (x ∈ S)*f S) = rare * roll L f := by
  induction L generalizing f with
  | nil => contradiction
  | cons y L ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp hn
    rw [roll_cons,roll_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · have hz : roll L (fun S => bit (x ∈ S)*f S) = 0 := by
        refine Eq.trans ?_ ((roll L).const 0)
        refine roll_congr L fun S hS => ?_
        rw [bit_false (fun h => hy (hS x h)),zero_mul]
      simp only [hz,mem_insert_self,bit_true,one_mul,hf,mix, mul_zero,zero_add]
      change rare * roll L f = rare * ((1-rare)*roll L f + rare*roll L f)
      ring
    have hne : x ≠ y := fun h => hy (h ▸ hx)
    have hh : ∀ S, f (insert y (insert x S)) = f (insert y S) := by
      intro S
      rw [insert_comm,hf]
    simp only [mem_insert,hne,false_or,ih hn hx hf,ih hn hx (f := fun S => f (insert y S)) hh]
    unfold mix
    ring

theorem roll_product {s : Finset X} (hn : L.Nodup) (hs : ∀ y ∈ s, y ∈ L)
    (a : X → ℝ) :
    roll L (fun F => ∏ y ∈ s, (a y + bit (y ∈ F))) = ∏ y ∈ s, (a y + rare) := by
  induction s using Finset.induction_on with
  | empty => simp [Mean.const]
  | @insert y s hy ih =>
    let f := fun F : Finset X => ∏ z ∈ s, (a z + bit (z ∈ F))
    have hf : ∀ F, f (insert y F) = f F := by
      intro F
      refine prod_congr rfl fun z hz => ?_
      have he : z ≠ y := by rintro rfl; contradiction
      simp only [mem_insert,he,false_or]
    have h := roll_hit hn (hs y (mem_insert_self ..)) hf
    have h₁ : roll L f = _ := ih fun z hz => hs z (mem_insert_of_mem hz)
    simp only [prod_insert hy]
    change roll L (fun F => (a y + bit (y ∈ F))*f F) = _
    simp only [add_mul,Mean.add,Mean.scale,h,h₁]

theorem roll_union {s : Finset X} (hn : L.Nodup) (hs : ∀ y ∈ s, y ∈ L)
    (B : Finset X) :
    roll L (fun F => bit (s ⊆ B ∪ F)) ≤ ∏ y ∈ s, (bit (y ∈ B) + rare) := by
  rw [← roll_product hn hs (fun y => bit (y ∈ B))]
  refine (roll L).mono fun F => ?_
  rw [bit_subset]
  refine prod_le_prod₀ (fun i _ => bit_nn _) fun i _ => ?_
  by_cases h : i ∈ B
  · rw [bit_true h]
    exact (bit_le _).trans (le_add_of_nonneg_right (bit_nn _))
  rw [bit_false h,zero_add,mem_union,or_iff_right h]

variable {A : Mean (Finset X)} {p : ℝ}

theorem Tame.with_extra (h : Tame A p) (s t : Finset X) (hd : Disjoint s t) :
    A (fun B => bit (s ⊆ B) * ∏ y ∈ t, (bit (y ∈ B) + rare)) ≤
      p^s.card * (p+rare)^t.card := by
  induction t using Finset.induction_on generalizing s with
  | empty => simpa using h s
  | @insert x t hx ih =>
    obtain ⟨he,hd⟩ := disjoint_insert_right.mp hd
    have h₁ := ih (insert x s) (disjoint_insert_left.mpr ⟨hx,hd⟩)
    have h₂ := mul_le_mul_of_nonneg_left (ih s hd) rare_pos.le
    have h₃ : ∀ B : Finset X, bit (s ⊆ B) * (∏ y ∈ insert x t, (bit (y ∈ B)+rare)) =
        bit (insert x s ⊆ B) * ∏ y ∈ t, (bit (y ∈ B)+rare) +
        rare * (bit (s ⊆ B) * ∏ y ∈ t, (bit (y ∈ B)+rare)) := by
      intro B
      rw [prod_insert hx,insert_subset_iff,bit_and]
      ring
    simp only [h₃,Mean.add,Mean.scale]
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [card_insert_of_notMem he, card_insert_of_notMem hx, pow_succ,pow_succ]
    ring

def expanded [Fintype X] (A : Mean (Finset X)) :=
  A.bind fun B => (roll (univ : Finset X).toList).map (fun F => B ∪ F)

theorem Tame.expand [Fintype X] (h : Tame A p) : Tame (expanded A) (p+rare) := by
  intro s
  have h₁ := h.with_extra ∅ s (by simp)
  simp only [empty_subset,bit_true,one_mul,card_empty,pow_zero] at h₁
  refine le_trans ?_ h₁
  exact A.mono (f := fun B => roll (univ : Finset X).toList (fun F => bit (s ⊆ B ∪ F)))
    fun B => roll_union (nodup_toList _) (by simp) B

end QXY.Ray
