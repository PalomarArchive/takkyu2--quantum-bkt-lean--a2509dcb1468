module

public import QXY.ClusterFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-point component is stored at its midpoint, larger stars retain their center. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}

theorem child_radius (hx : x ∈ held d A B F) (he : leader d A B x = .inl y)
    (ht : ¬TestSite d A B y) : oldRadius d r b A B x = r := by
  have hv : ¬TestSite d A B x := fun h => ht ((small_child hx he).2.1 h ▸ h)
  exact ite_eq_right hv

theorem small_fit (h : Sum.inl x ∈ nodes d A B F) (k : ℕ) :
    ∃ j, Fit d k A B F (.inl x) j := by
  obtain ⟨hx,he,hh⟩ := small_node h
  by_cases ht : TestSite d A B x
  · exact ⟨_,isolated_fit hx ht k⟩
  obtain ⟨y,hy,hv,hne⟩ := hh.resolve_left ht
  have hxy := (small_child hy hv).1
  have h₁ := (mem_filter.mp hx).1
  have h₂ := (mem_filter.mp hy).1
  by_cases h₀ : ∃ z ∈ held d A B F, leader d A B z = .inl x ∧ x ≠ z ∧ y ≠ z
  · obtain ⟨z,hz,hl,hx',hy'⟩ := h₀
    have h₃ := (mem_filter.mp hz).1
    refine ⟨.inr x,⟨⟨_,record_triple hxy (small_child hz hl).1 hne hx' hy',?_,?_⟩,?_,by simp⟩⟩
    · simp [pool,insert_subset_iff,small,h₁,h₂,h₃]
    · simp [owner,small,he,hv,hl]
    intro r b R s hb hs v hvr hvl
    rw [child_radius hvr hvl ht]
    change dist x (s v) + r ≤ 2*R
    have := hs.reach (small_child hvr hvl).1
    have := hb.pair
    have := hb.core
    omega
  obtain ⟨z,v,hv',ha,hm⟩ := record_pair hxy hne k
  refine ⟨.inl z,⟨⟨_,ha,?_,?_⟩,?_,by simp⟩⟩
  · simp [pool,insert_subset_iff,small,h₁,h₂]
  · simp [owner,small,he,hv]
  intro r b R s hb hs u hur hul
  rw [child_radius hur hul ht]
  change dist z (s u) + r ≤ R
  have hp : u=x ∨ u=y := by
    by_contra! hh
    exact h₀ ⟨u,hur,hul,hh.1.symm,hh.2.symm⟩
  have hv₀ : v ∈ tile d := (mem_filter.mp hv').1
  have hv := mid_covers hs hv₀ hb.pair z
  have hu : dist z (s u) ≤ R-r := by
    rcases hm with hm|hm <;> rw [hm.1,hm.2] at hv
    · rcases hp with rfl|rfl <;> first | exact hv.1 | exact hv.2
    rcases hp with rfl|rfl <;> first | exact hv.1 | exact hv.2
  have := hb.core; omega

theorem outputs (d k : ℕ) (A B F : Finset (Site n)) :
    ∃ v : Label n → Label n, ∀ i ∈ nodes d A B F, Fit d k A B F i (v i) := by
  suffices ∀ i, ∃ j, i ∈ nodes d A B F → Fit d k A B F i j by
    choose v hv using this
    exact ⟨v,hv⟩
  intro i
  by_cases h : i ∈ nodes d A B F
  · rcases i with x|x
    · obtain ⟨j,hj⟩ := small_fit h k
      exact ⟨j,fun _ => hj⟩
    obtain ⟨j,hj⟩ := big_fit h k
    exact ⟨j,fun _ => hj⟩
  exact ⟨i,fun hi => (h hi).elim⟩

def port (d k : ℕ) (A B F : Finset (Site n)) := (outputs d k A B F).choose
def renew (d k : ℕ) (A B F : Finset (Site n)) := (nodes d A B F).image (port d k A B F)
theorem port_fit (k : ℕ) (hi : i ∈ nodes d A B F) :
    Fit d k A B F i (port d k A B F i) := (outputs d k A B F).choose_spec _ hi

theorem renew_records (d k : ℕ) (A B F : Finset (Site n)) :
    Records (catalog d k) (renew d k A B F) ∅ (pool A B F) := by
  have h (j) : ∃ W, j ∈ renew d k A B F →
      W ∈ catalog d k j ∧ W ⊆ pool A B F ∧ ∀ w ∈ W, port d k A B F (owner d A B w) = j := by
    by_cases hh : j ∈ renew d k A B F
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      obtain ⟨W,hw,hs,ho⟩ := (port_fit k hi).pay
      exact ⟨W,fun _ => ⟨hw,hs,fun w hw' => congrArg _ (ho w hw')⟩⟩
    exact ⟨∅,fun he => (hh he).elim⟩
  choose W hw using h
  refine ⟨empty_subset _,W,fun x hx => ⟨(hw x hx).1,(hw x hx).2.1,by simp⟩,?_⟩
  intro x hx y hy he
  rw [disjoint_left]
  exact fun w hu hv => he (((hw x hx).2.2 w hu).symm.trans ((hw y hy).2.2 w hv))

end QXY.Cluster
