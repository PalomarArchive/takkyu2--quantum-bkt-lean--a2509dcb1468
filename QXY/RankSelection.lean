module

public import QXY.ClockRanks
public import QXY.FundRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taking the earliest and latest remaining clocks controls every rank by both endpoint heights. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {F : Mark.Field I} {S T : Finset I} {e t : I → ℝ} {i j : I}
    {h a : ℝ}

theorem Chronology.edge (c : Chronology F S t e) (hh : F.h ≤ h) (hi : i ∈ S) :
    |F.atHop i S| ≤ |F.c-F.h*totalSign e S|+h*(2*(prior t S i).card+1) := by
  have ht := (c.signs.restrict (filter_subset (fun j => t j < t i) S)).bound
  change |totalSign e (prior t S i)| ≤ ((prior t S i).card:ℝ) at ht
  have he : |e i| ≤ 1 := by rcases c.signs.all i hi with he|he <;> simp [he]
  rw [c.read hi]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_pos c.hp]
  refine mul_le_mul hh ?_ (abs_nonneg _) (c.hp.le.trans hh)
  have hb := abs_add_le (2*totalSign e (prior t S i)) (e i)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  linarith only [ht,he,hb]

def MeanEnds (F : Mark.Field I) (S : Finset I) (e : I → ℝ) (a : ℝ) :=
  |F.c-F.h*totalSign e S|+|F.c+F.h*totalSign e S| ≤ 2*a

theorem select_rank (c : Chronology F S t e) (hh : F.h ≤ h) (ha : MeanEnds F S e a)
    (hu : T ⊆ S) (ht : T.Nonempty) :
    ∃ i ∈ T, |F.atHop i S| ≤ a+h*((S.card:ℝ)-T.card+1) := by
  obtain ⟨i,hi,h₁⟩ := T.exists_min_image t ht
  obtain ⟨j,hj,h₂⟩ := T.exists_max_image t ht
  have h₃ : Disjoint (prior t S i) (nextSet t S j) := disjoint_left.mpr fun _ hv hw =>
    (mem_filter.mp hw).2.not_ge ((mem_filter.mp hv).2.le.trans (h₂ i hi))
  have h₄ : prior t S i ∪ nextSet t S j ⊆ S \ T := by
    intro k hk
    rcases mem_union.mp hk with h|h
    · exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hv => (mem_filter.mp h).2.not_ge (h₁ k hv)⟩
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hv => (mem_filter.mp h).2.not_ge (h₂ k hv)⟩
  have h₅ := card_le_card h₄
  rw [card_union_of_disjoint h₃,card_sdiff_of_subset hu,next_eq] at h₅
  have h₆ : ((prior t S i).card:ℝ)+(prior (-t) S j).card ≤ (S.card:ℝ)-T.card := by
    rw [← Nat.cast_sub (card_le_card hu)]
    exact_mod_cast h₅
  have hb := c.rewind.edge hh (hu hj)
  simp only [totalSign,Pi.neg_apply,sum_neg_distrib,mul_neg,sub_neg_eq_add] at hb
  unfold MeanEnds totalSign at ha
  have hd := c.edge hh (hu hi)
  unfold totalSign at hd
  by_cases he : |F.atHop i S| ≤ a+h*((S.card:ℝ)-T.card+1)
  · exact ⟨i,hi,he⟩
  exact ⟨j,hj,by linarith only [ha,hb,hd,he,mul_le_mul_of_nonneg_left h₆ (c.hp.le.trans hh)]⟩

end QXY.Polar
