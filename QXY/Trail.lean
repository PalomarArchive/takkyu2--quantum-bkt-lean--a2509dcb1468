module

public import QXY.Charge
import Mathlib.Tactic.Linarith

/-! A directed path extracted by testing the conservation law on the reachable set. -/

@[expose] public section
noncomputable section

open Classical List

namespace QXY

variable {n : ℕ} {x y z : Site n} {u v w : List (Arc n)} {a : Arc n}

inductive Walk : Site n → List (Arc n) → Site n → Prop where
  | nil (x : Site n) : Walk x [] x
  | cons {a : Arc n} {u : List (Arc n)} {y : Site n} : Walk (dst a) u y → Walk (src a) (a :: u) y

theorem Walk.append (h : Walk x u y) (g : Walk y v z) : Walk x (u++v) z := by
  induction h with
  | nil => exact g
  | cons _ ih => exact .cons (ih g)

theorem Walk.transfer {E : Type} [AddCommGroup E] (h : Walk x u y) (f : Site n → E) :
    QXY.transfer f u = f y - f x := by
  induction h with
  | nil => simp [QXY.transfer]
  | @cons a u y _ ih =>
    change f (dst a) - f (src a) + QXY.transfer f u = _
    rw [ih, add_comm, sub_add_sub_cancel]

theorem Walk.length (h : Walk x u y) : R y ≤ R x + u.length := by
  induction h with
  | nil => simp
  | @cons a u y _ ih =>
    have := R_arc a
    rw [List.length_cons]
    omega

theorem Walk.suffix (h : Walk x u y) (ha : a ∈ u) :
    ∃ v, v <+ u ∧ Walk (src a) v y := by
  induction h with
  | nil => simp at ha
  | @cons b u y h ih =>
    rcases List.mem_cons.mp ha with rfl | h'
    · exact ⟨_, List.Sublist.refl _, .cons h⟩
    obtain ⟨v,hv,g⟩ := ih h'
    exact ⟨v,hv.cons _,g⟩

/-- No edge of the pruned path starts at its endpoint. -/
theorem Walk.prune (h : Walk x u y) :
    ∃ v, v <+ u ∧ Walk x v y ∧ v.Nodup ∧ ∀ a ∈ v, src a ≠ y := by
  induction h with
  | nil => exact ⟨[],List.Sublist.refl _,.nil _,by simp⟩
  | @cons a u y _ ih =>
    by_cases he : src a = y
    · subst y
      exact ⟨[],List.nil_sublist _,.nil _,by simp⟩
    obtain ⟨v,hv,g,nd,avoid⟩ := ih
    by_cases ha : a ∈ v
    · obtain ⟨t,ht,hg⟩ := g.suffix ha
      exact ⟨t,(ht.trans hv).cons _,hg,nd.sublist ht,fun b hb => avoid b (ht.subset hb)⟩
    refine ⟨a::v,hv.cons_cons _,.cons g,.cons ha nd,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|h'
    · exact he
    · exact avoid b h'

def reaches (u : List (Arc n)) (x z : Site n) : Prop :=
  ∃ v, v ⊆ u ∧ Walk x v z

theorem reaches.add (h : reaches u x (src a)) (ha : a ∈ u) : reaches u x (dst a) := by
  obtain ⟨v,hv,g⟩ := h
  refine ⟨v++[a], ?_, g.append (.cons (.nil _))⟩
  intro b hb
  rcases List.mem_append.mp hb with h'|h'
  · exact hv h'
  · rw [List.mem_singleton.mp h']; exact ha

def Routes (u : List (Arc n)) (x y : Site n) : Prop :=
  ∀ f : Site n → ℤ, transfer f u = f y - f x

theorem Routes.reachable (h : Routes u x y) : reaches u x y := by
  by_contra hn
  let f (z : Site n) : ℤ := if reaches u x z then 0 else 1
  have hx : reaches u x x := ⟨[],List.nil_subset _,.nil _⟩
  have ht : transfer f u ≤ 0 := by
    have hw : ∀ a ∈ u, gradient f a ≤ (0 : ℤ) := by
      intro a ha
      rw [gradient, sub_nonpos]
      by_cases hr : reaches u x (src a)
      · simp [f, hr, hr.add ha]
      · simp only [f, ite_eq_right hr]; split <;> simp
    have he := List.sum_le_sum (g := fun _ => (0 : ℤ)) hw
    simpa only [List.map_const', List.sum_replicate, smul_zero, transfer] using he
  rw [h f] at ht
  simp [f, hn, hx] at ht

theorem Routes.trail (h : Routes u x y) :
    ∃ v, v ⊆ u ∧ Walk x v y ∧ v.Nodup ∧ ∀ a ∈ v, src a ≠ y := by
  obtain ⟨w,hw,gw⟩ := h.reachable
  obtain ⟨v,hv,e⟩ := gw.prune
  exact ⟨v,fun _ h => hw (hv.subset h),e⟩

theorem split_subword (h : v.Nodup) (hv : v ⊆ u) :
    ∃ w, u.Perm (v ++ w) := by
  induction v generalizing u with
  | nil => exact ⟨u,List.Perm.refl _⟩
  | cons a v ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp h
    have hsub : v ⊆ u.erase a := fun b hb =>
      (List.mem_erase_of_ne (show b ≠ a by rintro rfl; contradiction)).mpr
        (hv (List.mem_cons_of_mem _ hb))
    obtain ⟨w,hw⟩ := ih nd hsub
    exact ⟨w,(List.perm_cons_erase (hv (List.mem_cons_self ..))).trans (hw.cons a)⟩

end QXY
