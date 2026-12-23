module

public import QXY.SelectMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positivity of the inverse and a uniform bound on every insertion ratio. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {u v : ℝ} {i : I}

variable {N : ℕ}

structure Controlled (f : Finset I → ℝ) (y b : ℝ) (N : ℕ) : Prop where
  unit : f ∅ = 1
  next : ∀ S : Finset I, S.card < N → ∀ i ∉ S, ∃ g,
    Expense S y g b ∧ ∀ A ⊆ S, f (insert i A) = f A * (1 + g A)

theorem insert_error (hc : Controlled f y b N) (hh : S.card < N) (hi : i ∉ S)
    (hz : 0 ≤ Zp u f S) (hp : GoodMoments u y f S) :
    |Zp u f (insert i S) - (1-u)*Zp u f S| ≤ Zp u f S * b := by
  obtain ⟨g,hg,he⟩ := hc.next _ hh _ hi
  have ht := hg.act hz hp ∅
  rw [card_empty,pow_zero,mul_one] at ht
  refine (le_of_eq (congrArg abs ?_)).trans ht
  rw [Zp,invert_insert _ _ hi,show ∀ a c : ℝ, -u*a+c-(1-u)*a=c-a from fun a c => by ring]
  rw [invert,invert,← sum_sub_distrib,mass]
  exact sum_congr rfl fun A ha => by
    simp only [select,bit_true (empty_subset _),he A (mem_powerset.mp ha)]
    ring

structure Working (u y b : ℝ) : Prop where
  pos : 0 ≤ u
  mag : 1 ≤ y
  rate : b < 1-u
  charge : u ≤ (y-1)*(1-u-b)

theorem signed_bounds (hc : Controlled f y b N) (hu : Working u y b)
    (hh : S.card ≤ N) : 0 < Zp u f S ∧ Zp u f S ≤ (1-u+b)^S.card ∧ GoodMoments u y f S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hr (T : Finset I) (i : I) (hi : i ∉ T) (he : insert i T = S) :
        0 < Zp u f T ∧ Zp u f T ≤ (1-u+b)^T.card ∧ GoodMoments u y f T ∧
          (1-u-b)*Zp u f T ≤ Zp u f S ∧ Zp u f S ≤ (1-u+b)*Zp u f T := by
      have hlt : T.card < S.card := by rw [← he,card_insert_of_notMem hi]; omega
      obtain ⟨hz,hv,hp⟩ := ih T (he ▸ ssubset_insert hi) (hlt.le.trans hh)
      have hg := insert_error hc (hlt.trans_le hh) hi hz.le hp
      rw [he,abs_le] at hg
      exact ⟨hz,hv,hp,by linarith,by linarith⟩
    have h : 0 < Zp u f S ∧ Zp u f S ≤ (1-u+b)^S.card := by
      rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
      · simp [h,Zp,hc.unit]
      obtain ⟨ht,ht',_,hl,hg⟩ := hr _ i (notMem_erase _ _) (insert_erase hi)
      have hv := (hc.next _ (lt_of_lt_of_le (card_erase_lt_of_mem hi) hh) i
        (notMem_erase _ _)).choose_spec.1.nn
      refine ⟨(mul_pos (sub_pos.mpr hu.rate) ht).trans_le hl,hg.trans ?_⟩
      have hn : S.card = (S.erase i).card + 1 := by
        exact (congrArg Finset.card (insert_erase hi)).symm.trans
          (card_insert_of_notMem (by simp))
      rw [hn,pow_succ']
      exact mul_le_mul_of_nonneg_left ht' (by linarith [hu.rate])
    refine ⟨h.1,h.2,probe_step hu.pos hu.mag h.1.le fun T i hi he => ?_⟩
    obtain ⟨ht,_,hp,hl,_⟩ := hr T i hi he
    exact ⟨hp,(mul_le_mul_of_nonneg_right hu.charge ht.le).trans
      ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu.mag)))⟩

end QXY.Mark
