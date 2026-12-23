module

public import QXY.SelectMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-sided logarithmic tests on a face of a Boolean cube. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

def interval (S : Finset I) (y M : ℝ) (h : Finset I → ℝ) : Prop :=
  mass S h ∅ = M ∧ Probe S y h M ∧ ∀ T ⊆ S, M ≤ mass S h T

def Inspected (S : Finset I) (y l r : ℝ) (g : Finset I → ℝ) : Prop :=
  ∀ ⦃M : ℝ⦄ ⦃h⦄, 0 ≤ M → interval S y M h →
    M*l ≤ ∑ A ∈ S.powerset, h A*g A ∧ (∑ A ∈ S.powerset, h A*g A) ≤ M*r

theorem Expense.inspected (hf : Expense S y f a) : Inspected S y (-a) a f := by
  intro M h hm hh
  have he := hf.act hm hh.2.1 ∅
  simpa only [mass,bit_true (empty_subset _),mul_one,card_empty,pow_zero,abs_le,mul_neg] using he

theorem Inspected.relax (hf : Inspected S y l r f) (ha : a ≤ l) (hb : r ≤ b) :
    Inspected S y a b f := by
  intro M h hm hh
  exact ⟨(mul_le_mul_of_nonneg_left ha hm).trans (hf hm hh).1,
    (hf hm hh).2.trans (mul_le_mul_of_nonneg_left hb hm)⟩

theorem Inspected.congr (hf : Inspected S y l r f) (he : ∀ A ⊆ S, f A = g A) :
    Inspected S y l r g := by
  intro M h hm hh
  rw [sum_congr rfl (g := fun A => h A*f A) (fun A ha => by rw [← he _ (mem_powerset.mp ha)])]
  exact hf hm hh

def mix (v : ℝ) (f g : Finset I → ℝ) (A : Finset I) := (1-v)*f A + v*g A

theorem Inspected.mix (hf : Inspected S y l r f) (hg : Inspected S y l r g)
    (hv : v ∈ Set.Icc (0:ℝ) 1) : Inspected S y l r (mix v f g) := by
  intro M h hm hh
  have he (k : Finset I → ℝ) (t : ℝ) :
      (∑ A ∈ S.powerset, h A * (t*k A)) = t * (∑ A ∈ S.powerset, h A*k A) := by
    simp only [mul_sum,mul_left_comm t]
  simp only [QXY.Mark.mix,mul_add,sum_add_distrib,he]
  obtain ⟨h₁,h₂⟩ := hf hm hh
  obtain ⟨h₃,h₄⟩ := hg hm hh
  have ha := sub_nonneg.mpr hv.2
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₃ hv.1]
  linarith only [mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_left h₄ hv.1]

def deltaOn (f : Finset I → ℝ) (i : I) (A : Finset I) := f (insert i A)-f A

structure Cage (S : Finset I) (y l r : ℝ) (f : Finset I → ℝ) : Prop where
  inspect : ∀ {T B : Finset I} {i}, insert i T ⊆ S → i ∉ T → B ⊆ S → Disjoint (insert i T) B →
    Inspected T y l r (fun A => deltaOn f i (A ∪ B))

theorem Cage.edge (hf : Cage (insert i S) y l r f) (hi : i ∉ S) :
    Inspected S y l r (deltaOn f i) := by
  simpa using hf.inspect (Subset.refl _) hi (empty_subset _) (disjoint_empty_right _)

theorem Cage.smaller (hf : Cage (insert i S) y l r f) : Cage S y l r f :=
  ⟨fun ht hi hb hd => hf.inspect (ht.trans (subset_insert ..)) hi (hb.trans (subset_insert ..)) hd⟩

theorem Cage.cut (hf : Cage (insert i S) y l r f) (hi : i ∉ S) :
    Cage S y l r (fun A => f (insert i A)) := by
  constructor
  intro T B j ht hj hb hd
  have hn := mt (@ht i) hi
  have hh := hf.inspect (ht.trans (subset_insert ..)) hj (insert_subset_insert i hb)
    (disjoint_insert_right.mpr ⟨hn,hd⟩)
  simpa only [deltaOn,union_insert,insert_comm j i] using hh

theorem Cage.path (hf : Cage (insert i S) y l r f) (hi : i ∉ S)
    (hv : v ∈ Set.Icc (0:ℝ) 1) : Cage S y l r (mix v f (fun A => f (insert i A))) := by
  constructor
  intro T B j ht hj hb hd
  exact ((hf.smaller.inspect ht hj hb hd).mix ((hf.cut hi).inspect ht hj hb hd) hv).congr
    fun _ _ => by unfold mix deltaOn; ring

end QXY.Mark
