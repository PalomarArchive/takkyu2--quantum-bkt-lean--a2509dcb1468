module

public import QXY.CubeSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positivity and monomial bounds for every face, by simultaneous induction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

open Real

theorem sound_step (hu : 0 ≤ u) (hy : 1 ≤ y) (hp : 0 < Zp u f S)
    (hr : ∀ T : Finset I, ∀ i ∉ T, insert i T = S →
      Sound T u y f ∧ u*Zp u f T ≤ (y-1)*Zp u f S) : Sound S u y f := by
  refine ⟨hp,mass_empty _ _ _,probe_step hu hy hp.le fun T j hj he =>
    ⟨(hr T j hj he).1.2.2.1,(hr T j hj he).2⟩,?_⟩
  intro A hA
  induction A using Finset.induction_on with
  | empty => rw [mass_empty]; exact le_rfl
  | @insert i A hi ih =>
    obtain ⟨he,ht⟩ := insert_subset_iff.mp hA
    have hr' := (hr _ i (notMem_erase _ _) (insert_erase he)).1
    have he' := hr'.2.2.2 A (subset_erase.mpr ⟨ht,hi⟩)
    have ha := mass_step u f (notMem_erase i S) A
    rw [insert_erase he] at ha
    rw [ha]
    exact (ih ht).trans (le_add_of_nonneg_right (mul_nonneg hu (hr'.1.le.trans he')))

structure Valid (u y l : ℝ) : Prop where
  nn : 0 ≤ u
  mag : 1 ≤ y
  pos : u < exp l
  cost : u ≤ (y-1)*(exp l-u)

theorem sound_cube (hv : Valid u y l) (hf : Cage S y l r f) :
    Sound S u y (bol f) ∧ ∀ T : Finset I, ∀ i ∉ T, insert i T = S →
      (exp l-u) * Zp u (bol f) T ≤ Zp u (bol f) S ∧
      Zp u (bol f) S ≤ (exp r-u) * Zp u (bol f) T := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    have hk (T : Finset I) (i : I) (hi : i ∉ T) (he : insert i T = S) :
        (exp l-u) * Zp u (bol f) T ≤ Zp u (bol f) S ∧
        Zp u (bol f) S ≤ (exp r-u) * Zp u (bol f) T := by
      subst S
      obtain ⟨ha,hb⟩ := along_side (u := u) (hf.edge hi)
        fun t ht => (ih T (ssubset_insert hi) (hf.path hi ht)).1
      rw [Zp,invert_insert _ _ hi]
      unfold Zp at *
      constructor <;> linarith
    have hp : 0 < Zp u (bol f) S := by
      rcases S.eq_empty_or_nonempty with hS|⟨i,hi⟩
      · simp [hS,Zp,bol,exp_pos]
      have he := hk _ _ (notMem_erase _ _) (insert_erase hi)
      have hf' : Cage (insert i (S.erase i)) y l r f := by rwa [insert_erase hi]
      have ht := (ih _ (erase_ssubset hi) hf'.smaller).1.1
      exact (mul_pos (sub_pos.mpr hv.pos) ht).trans_le he.1
    refine ⟨sound_step hv.nn hv.mag hp ?_,hk⟩
    intro T i hi he
    subst S
    have hu := (ih T (ssubset_insert hi) hf.smaller).1
    refine ⟨hu,(mul_le_mul_of_nonneg_right hv.cost hu.1.le).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk T i hi rfl).1 (sub_nonneg.mpr hv.mag)

theorem sound_edge (hv : Valid u y l) (hf : Cage (insert i S) y l r f) (hi : i ∉ S) :
    (exp l-u) * Zp u (bol f) S ≤ Zp u (bol f) (insert i S) ∧
    Zp u (bol f) (insert i S) ≤ (exp r-u) * Zp u (bol f) S :=
  (sound_cube hv hf).2 _ _ hi rfl

end QXY.Mark
