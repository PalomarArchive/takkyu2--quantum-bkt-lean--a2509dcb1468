module

public import QXY.Quiet
public import QXY.Spike
public import QXY.Survival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterate the center and probability estimates with a common lower bound for all offsets. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n a : ℕ} {i j : Scale} {C : Ground n → Prop} {g p p' : ℝ}

def Credit (n : ℕ) (g p : ℝ) (P : Finset (Site n) → ℝ) :=
  (∀ X, 0 ≤ P X ∧ P X ≤ 1) ∧ ∀ A : Law n, Tame A p → g/2 ≤ A P

def Guarantee (a : ℕ) (C : Ground n → Prop) (g p : ℝ) (i : Scale) :=
  ∃ P, Credit n g p P ∧ ∀ M, C M → ∀ (s : Metric n i) A,
    Can M (Region (Quiet a s) A (i.r-a)) (P A)

theorem Tame_up {A : Law n} (ha : Tame A p) (hp : 0 ≤ p) (he : p ≤ p') : Tame A p' :=
  fun X => (ha X).trans (pow_le_pow_left₀ hp he _)

theorem last_credit (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hp : (side n:ℝ)^2*p ≤ 1/2) :
    Credit n g p (fun X => g*bit (X = ∅)) := by
  refine ⟨fun X => ⟨mul_nonneg hg (bit_nn _), (mul_le_of_le_one_right hg (bit_le _)).trans hg'⟩,?_⟩
  intro A ha
  have ht : ∀ x : Site n, A (fun X => bit (x ∈ X)) ≤ p := by
    intro x
    simpa only [singleton_subset_iff,card_singleton,pow_one] using ha {x}
  have he := A.mono (f := fun X => 1 - bit (X = ∅))
    (g := fun X => ∑ x : Site n, bit (x ∈ X)) empty_deficit
  rw [A.sub,A.const,A.total (fun x X => bit (x ∈ X))] at he
  have hh := he.trans (sum_le_sum (fun x _ => ht x))
  rw [sum_const,card_univ,card_site,nsmul_eq_mul,Nat.cast_pow] at hh
  rw [A.scale]
  nlinarith

theorem last_stage (hg : 0 ≤ g) (hg' : g ≤ 1) (hp : (side n:ℝ)^2*p ≤ 1/2)
    (hi : i.D ≤ 3) (he : ∀ M, C M → Ends M g) : Guarantee a C g p i := by
  refine ⟨_,last_credit hg hg' hp,fun M hm s A => ?_⟩
  by_cases ha : A = ∅
  · rw [bit_true ha,mul_one]
    refine ⟨side n,by unfold side; omega,fun u hu h => ?_⟩
    have hf := incline_lifted hi s
    have hv := h _ ⟨1,hf⟩ (incline_grid hi s)
      ⟨(incline_flat hi s).quiet,by simp [pins,ha]⟩
    exact he M hm _ (by rw [flux_curl hf,Int.cast_one]) (incline_energy hi s) _ hu hv
  rw [bit_false ha,mul_zero]
  exact ⟨1,by decide,play_zero _ _ _⟩

theorem next_credit {P : Finset (Site n) → ℝ} (w : Layer)
    (hp : 0 ≤ p) (hp' : (w.q.prob+((2*w.d+1:ℝ)^2)*p)*p ≤ p')
    (h : Credit n g p' P) : Credit n g p (fun A => (square n w.d).kernel A w.q P) := by
  refine ⟨fun A => ⟨(Mean.nonneg _ (fun X => (h.1 X).1)),?_⟩,?_⟩
  · exact (Mean.mono _ (g := fun _ => 1) (fun X => (h.1 X).2)).trans_eq (Mean.const _ _)
  intro A ha
  have hh := (square n w.d).pass w.q hp ha ((2*w.d+1)^2) (fun x => by
    convert disk_card x w.d using 2
    ext y
    rw [candidates,mem_filter,mem_disk]
    exact and_iff_right (mem_univ _))
  push_cast at hh
  exact h.2 _ (Tame_up hh (mul_nonneg (add_nonneg w.q.lo (mul_nonneg (sq_nonneg _) hp)) hp) hp')

theorem previous (k : Jump i j) (hh : k.d < side n) (w : Layer)
    (hd : w.d = k.d) (ha : a ≤ i.r) (hr : w.r = i.r-a)
    (hp : 0 ≤ p) (hp' : (w.q.prob+((2*w.d+1:ℝ)^2)*p)*p ≤ p')
    (test : ∀ s : Metric n i, Tests w n (Quiet a s))
    (pay : ∀ M, C M → Pays M w.E w.q) (h : Guarantee a C g p' j) :
    Guarantee a C g p i := by
  obtain ⟨P,hP,h⟩ := h
  refine ⟨_,next_credit w hp hp' hP,fun M hm s A => ?_⟩
  have he : Apart k.d (solo w.d A) := hd ▸ isolated w.d A
  let s' := shorten k s hh he
  rw [← hr]
  have hc : w.r + w.d ≤ j.r-a := by have := k.cover; omega
  refine gather (test s) (pay M hm) hc ?_ (h M hm s')
  intro f hf
  rw [hr]
  exact ⟨hf.old k,fun _ => hf.center k ha⟩

end QXY.Rough
