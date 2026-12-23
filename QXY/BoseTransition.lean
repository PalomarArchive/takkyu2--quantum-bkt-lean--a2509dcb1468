module

public import QXY.BoseRegions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Disjoint temperature regimes and the first and last boundaries without a monotonicity hypothesis. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Filter Topology

variable {ν : ℕ} {β : ℝ} {p : QXY.Ray.Settings}

theorem disjoint_regimes (ν : ℕ) (β : ℝ) : ¬ (shortRange ν β ∧ algebraicRange ν β) := by
  rintro ⟨⟨_,h⟩,c,d,q,_,hd,_,hg⟩
  obtain ⟨n,hn⟩ := ((h false).eventually_lt_const hd).exists
  exact hn.not_ge ((hg n).1 false)

theorem short_of_hot (hb : 0 < β) (hh : Hot ν β) : shortRange ν β := by
  have hd : ∀ l : ℕ, (1/2:ℝ)^l = Real.exp (-Real.log 2 * l) := by
    intro l
    rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),one_div]
  refine ⟨⟨max (2*β⁻¹) 16,Real.log 2,by positivity,Real.log_pos (by norm_num),
    fun n => ⟨fun x => ?_,fun i => ?_⟩⟩,hot_vanish hb hh⟩
  · rw [← hd]
    exact (hot_G hb hh x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  rw [← hd]
  exact (hot_U hb hh n i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (by positivity))

theorem algebraic_of_cold (h : Stable p ν) (hb : 1 ≤ β) : algebraicRange ν β :=
  ⟨ν/9,3/10,1/2048,div_pos h.pos (by norm_num),by norm_num,by norm_num,
    fun n => ⟨low_modulus h hb n,low_green h hb⟩⟩

theorem thermal_edges (h : Stable p ν) :
    ∃ u v : ℝ, 0 < u ∧ u ≤ v ∧ v ≤ 1 ∧
      (∀ β, 0 < β → β < u → shortRange ν β) ∧ (∀ β > v, algebraicRange ν β) ∧
      (∀ s > u, ∃ β, u ≤ β ∧ β < s ∧ ¬ shortRange ν β) ∧
      (∀ s < v, ∃ β, 0 < β ∧ s < β ∧ β ≤ v ∧ ¬ algebraicRange ν β) := by
  obtain ⟨a,ha,hot⟩ := hot_exists ν
  let A := {t : ℝ | 0 < t ∧ ¬ shortRange ν t}
  let B := {t : ℝ | 0 < t ∧ ¬ algebraicRange ν t}
  have h₁ : A.Nonempty := ⟨1,zero_lt_one,fun hs =>
    disjoint_regimes ν 1 ⟨hs,algebraic_of_cold h le_rfl⟩⟩
  have h₂ : a ∈ B := ⟨ha,fun hc => disjoint_regimes ν a
    ⟨short_of_hot ha (hot a ha le_rfl),hc⟩⟩
  have h₃ : B.Nonempty := ⟨a,h₂⟩
  have hlo : ∀ t ∈ A, a ≤ t := fun t ht => le_of_not_gt fun he =>
    ht.2 (short_of_hot ht.1 (hot _ ht.1 he.le))
  have hhi : ∀ t ∈ B, t ≤ 1 := fun t ht => le_of_not_gt fun he =>
    ht.2 (algebraic_of_cold h he.le)
  have hA : BddBelow A := ⟨a,hlo⟩
  have hB : BddAbove B := ⟨1,hhi⟩
  have hp := ha.trans_le (le_csSup hB h₂)
  have hs : ∀ t, 0 < t → t < sInf A → shortRange ν t := fun t ht he =>
    by_contra fun hn => he.not_ge (csInf_le hA ⟨ht,hn⟩)
  have hl : ∀ t > sSup B, algebraicRange ν t := fun t ht =>
    by_contra fun hn => ht.not_ge (le_csSup hB ⟨hp.trans ht,hn⟩)
  refine ⟨sInf A,sSup B,ha.trans_le (le_csInf h₁ hlo),?_,csSup_le h₃ hhi,hs,hl,?_,?_⟩
  · apply le_of_not_gt
    intro ht
    obtain ⟨t,hv,hu⟩ := exists_between ht
    exact disjoint_regimes ν t ⟨hs t (hp.trans hv) hu,hl t hv⟩
  · intro s he
    obtain ⟨t,ht,hh⟩ := exists_lt_of_csInf_lt h₁ he
    exact ⟨t,csInf_le hA ht,hh,ht.2⟩
  intro s he
  obtain ⟨t,ht,hh⟩ := exists_lt_of_lt_csSup h₃ he
  exact ⟨t,ht.1,hh,le_csSup hB ht,ht.2⟩

end QXY.Bose
