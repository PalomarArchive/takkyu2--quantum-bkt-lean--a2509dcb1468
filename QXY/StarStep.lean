module

public import QXY.WitnessTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single thinning step under any joint bound on specified defects. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

structure Vicinity (X : Type) where
  G : X → X → Prop
  refl : ∀ x, G x x
  symm : ∀ x y, G x y → G y x

namespace Vicinity

variable {X : Type} (V : Vicinity X) (A F : Finset X)

def group := (best_exists V.G A V.refl).choose

theorem best : Best V.G A (V.group A) := (best_exists V.G A V.refl).choose_spec

theorem cover : Covers V.G A (V.group A) := (V.best A).1

def keep := (V.group A).filter (fun x => ¬ alone V.G A x ∨ x ∈ F)

theorem keep_sub : V.keep A F ⊆ A := (filter_subset ..).trans (V.cover A).1

theorem reassign {x : X} (hx : x ∈ A) (he : ¬ alone V.G A x ∨ x ∈ F) :
    ∃ y ∈ V.keep A F, V.G y x := by
  obtain ⟨y,hy,hg⟩ := (V.cover A).2 _ hx
  refine ⟨y,mem_filter.mpr ⟨hy,or_iff_not_imp_left.mpr ?_⟩,hg⟩
  intro hh
  have ha := of_not_not hh
  have he' := ha _ hx hg
  subst y
  exact he.resolve_left hh

variable [Fintype X] (q : Chance)

def kernel := (coins q (univ : Finset X).toList).map (V.keep A)

theorem kernel_bound (S : Finset X) :
    V.kernel A q (fun B => bit (S ⊆ B)) ≤ asks V.G q S S A := by
  let a (x : X) := bit (own V.G S S A x)
  let L := (univ : Finset X).toList
  change coins q L (fun F => bit (S ⊆ V.keep A F)) ≤
    bit (S ⊆ A) * ∏ x ∈ S, (a x + q.prob)
  have hL : ∀ x ∈ S, x ∈ L := by simp [L]
  rw [← coins_product q (nodup_toList _) hL a,← (coins q L).scale]
  apply (coins q L).mono
  intro F
  by_cases h : S ⊆ V.keep A F
  · rw [bit_true h,bit_true (h.trans (V.keep_sub A F)),one_mul]
    refine one_le_prod₀ (fun x hx => ?_)
    by_cases hf : x ∈ F
    · rw [bit_true hf]
      exact le_add_of_nonneg_left (bit_nn _)
    have hcg : S ⊆ V.group A := h.trans (filter_subset ..)
    obtain ⟨y,hy,hd,he,hu⟩ := (V.best A).witness V.refl V.symm (hcg hx)
      ((mem_filter.mp (h hx)).2.resolve_right hf)
    have hh : own V.G S S A x := ⟨y,hy,fun h' => hd (hcg h'),he,fun z hz => hu z (hcg hz)⟩
    rw [show a x = 1 from bit_true hh]
    exact le_add_of_nonneg_right (bit_nn _)
  rw [bit_false h]
  exact mul_nonneg (bit_nn _) (prod_nonneg fun _ _ => add_nonneg (bit_nn _) (bit_nn _))

theorem pass {p : ℝ} {P : Mean (Finset X)} (hp : 0 ≤ p) (ha : Tame P p) (d : ℕ)
    (hd : ∀ x, (candidates V.G x).card ≤ d) :
    Tame (P.bind fun A => V.kernel A q) ((q.prob+d*p)*p) := by
  intro S
  exact (P.mono (fun A => V.kernel_bound A q S)).trans
    ((asks_bound V.G q hp ha d hd S S).trans_eq (mul_pow _ _ _).symm)

end Vicinity

end QXY.Rough
