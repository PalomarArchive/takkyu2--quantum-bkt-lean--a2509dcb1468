module

public import QXY.Ground
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Budgets for Gaussian channels, uniform over all real centers and all source constraints. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray Real

variable {n : ℕ} {δ E : ℝ} {q : Chance}

def normal (δ : ℝ) (v : Stream n) (b : ℝ) : Ground n :=
  ⟨gaussian δ v,fun _ => Real.exp_pos _,b⟩

theorem normal_ratio (v : Stream n) : LocalRatio (gaussian δ v) := by
  have he : gaussian δ v = boltz (fun e u => -δ*(u-v e)^2) := by
    funext x
    simp only [gaussian,boltz,composed,energy,mul_sum,Pi.sub_apply]
  rw [he]
  exact fun x s t => boltz_ratio _ x s t

theorem normal_pays (hd : 0 < δ)
    (hq : 8*Real.exp (-π*(π/(δ*E))) ≤ q.prob) (v : Stream n) (b : ℝ) :
    Pays (normal δ v b) E q := by
  intro t ht h _
  by_cases hz : t = 0
  · subst t; exact split_null _ _
  have hE : 0 < energy t := by
    obtain ⟨e,he⟩ := Function.ne_iff.mp hz
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨e,mem_univ _,sq_pos_of_ne_zero he⟩
  let a := Real.exp (-π*(π/(δ*E)))
  have ha : Real.exp (-π*(π/(δ*energy t))) ≤ a := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_left pi_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left h hd.le)) (neg_nonpos.mpr pi_pos.le)
  have hu : 4*a < 1 := by unfold a; linarith [q.hi]
  exact split_line (normal_ratio v) ht (normal_law hd hE ha hu v)
    (by unfold a; nlinarith [sq_nonneg (Real.exp (-π*(π/(δ*E)) ) )])

theorem normal_end (hd : 0 < δ) (v : Stream n) (b : ℝ) :
    Ends (normal δ v b) (Real.exp (-18*δ)) := by
  let M := normal δ v b
  intro t ht he a ha hper
  have hw : ∀ x, M.W (x+t) = M.W x + 1 := by
    intro x
    rw [Ground.W,Ground.W,map_add,ht]
    ring
  have hw' : ∀ x, M.W (x+ -t) = M.W x + -1 := by
    intro x
    rw [Ground.W,Ground.W,map_add,map_neg,ht]
    ring
  have h₂ : Period a (-t) := fun x => by rw [← hper (x + -t),neg_add_cancel_right]
  have hh := (moved_count ha hper hw).add (moved_count ha h₂ hw')
  refine hasSum_le (fun x => ?_) ((slice_density ha M.W 0).total.hasSum.mul_left _) hh
  have hu : energy (x+t-v) ≤ energy (x-v) + 18 ∨
      energy (x+ -t-v) ≤ energy (x-v) + 18 := by
    have h₁ := line_square t x v 1
    have h₂ := line_square t x v (-1)
    rw [one_smul] at h₁
    rw [neg_smul,one_smul] at h₂
    by_cases h : energy (x+t-v) ≤ energy (x-v) + 18
    · exact Or.inl h
    right; linarith
  have hs : Real.exp (-18*δ)*M.w x ≤ M.w (x+t) + M.w (x+ -t) := by
    rcases hu with h|h
    · refine le_trans ?_ (le_add_of_nonneg_right (M.pos _).le)
      change _ * gaussian δ v x ≤ gaussian δ v _
      rw [gaussian,gaussian,← Real.exp_add,Real.exp_le_exp]
      nlinarith
    refine le_trans ?_ (le_add_of_nonneg_left (M.pos _).le)
    change _ * gaussian δ v x ≤ gaussian δ v _
    rw [gaussian,gaussian,← Real.exp_add,Real.exp_le_exp]
    nlinarith
  simpa only [mul_assoc,add_mul] using mul_le_mul_of_nonneg_right hs ((slice_density ha M.W 0).nn x)

end QXY.Rough
