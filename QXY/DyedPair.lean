module

public import QXY.CleanLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with the two signs of a pair insertion at fixed endpoints of the time layer. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray QXY.Dipole

variable {n m ν d : ℕ} {p : Settings}

def pairFee (x : Site n) (B : Finset (Site n)) :=
  prize (route x).trial B * reward (lengthCost x)

theorem pairFee_le (x : Site n) (B : Finset (Site n)) : pairFee x B ≤ 2 := by
  have hh : 0 < lengthCost x := (route x).trial.pos
  refine (mul_le_of_le_one_left (reward_pos _).le
    ((prize_le (route x).trial B).trans (gain_range ..).2)).trans ?_
  exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr soft_pos.le) (by positivity)))

theorem source_all (C : Channels n) (x : Site n) (D : Site n → ℝ) :
    pairFee x C.B * (∑' z, transport C D z) ≤
      (∑' z, transport C (changed x D 1) z) + (∑' z, transport C (changed x D (-1)) z) := by
  by_cases hx : x = 0
  · subst x
    have he (t : ℝ) : changed (0:Site n) D t = D := by
      funext y
      simp [changed,chargePair]
    rw [he,he,← two_mul]
    exact mul_le_mul_of_nonneg_right (pairFee_le ..) (tsum_nonneg (transport_weight C D).nn)
  exact channel_source C hx D

theorem pairFee_zero (x : Site n) {B : Finset (Site n)} (hb : 0 ∈ B ∨ x ∈ B) :
    pairFee x B = 0 := by
  rw [pairFee,prize,(route x).endsAt,ite_eq_left hb,zero_mul]

theorem channelled_nn (p : Settings) (ν : ℕ) (σ τ : State m n) (q : Shot n)
    (B : Finset (Site n)) (y : Script n d × Current n) : 0 ≤ channelled p ν σ τ q B y :=
  mul_nonneg (mul_nonneg (remaining_nn ..) (tags_nn ..)) ((transport_weight ..).nn _)

theorem channelled_pair (p : Settings) (ν : ℕ) (σ τ : State m n)
    (B : Finset (Site n)) (x : Site n) (s : Script n d) :
    pairFee x B * (∑' z, channelled p ν σ τ none B (s,z)) ≤
      (∑' z, channelled p ν σ τ (some (0,x)) B (s,z)) +
        (∑' z, channelled p ν σ τ (some (x,0)) B (s,z)) := by
  by_cases hb : 0 ∈ B ∨ x ∈ B
  · rw [pairFee_zero x hb,zero_mul]
    exact add_nonneg (tsum_nonneg (fun _ => channelled_nn ..))
      (tsum_nonneg (fun _ => channelled_nn ..))
  have h₁ : ∀ y ∈ B, ¬touches y (some (0,x)) := by
    rintro y hy (rfl|rfl)
    · exact hb (.inl hy)
    exact hb (.inr hy)
  have h₂ : ∀ y ∈ B, ¬touches y (some (x,0)) := by
    rintro y hy (rfl|rfl)
    · exact hb (.inr hy)
    exact hb (.inl hy)
  simp only [channelled,tags_eq h₁,tags_eq h₂,wanted_zero,wanted_plus,wanted_minus,tsum_mul_left]
  rw [mul_left_comm (pairFee x B),← mul_add]
  exact mul_le_mul_of_nonneg_left (source_all (profiles p (reference n) B) x (demand σ τ s))
    (mul_nonneg (remaining_nn ..) (tags_nn ..))

theorem dye_pair (h : Stable p ν) (hm : 2*ν ≤ m) (σ τ : State m n)
    (B : Finset (Site n)) (x : Site n) (d : ℕ) :
    pairFee x B * (∑' s : Script n d, dye p ν σ τ none B s) ≤
      (∑' s : Script n d, dye p ν σ τ (some (0,x)) B s) +
      (∑' s : Script n d, dye p ν σ τ (some (x,0)) B s) := by
  have hh (q : Shot n) := clean_push p ν σ τ q B d
  have hw (q : Shot n) := (hh q).weight (dye_weight h hm σ τ q B d)
  have he (q : Shot n) := ((shift_series
    (dye_weight h hm σ τ q B d).sum.hasSum (hh q)).tsum_eq).symm
  simp_rw [he,fun q => (hw q).sum.tsum_prod]
  rw [← tsum_mul_left,← ((hw _).sum.prod.tsum_add (hw _).sum.prod)]
  exact ((hw _).sum.prod.mul_left _).tsum_le_tsum (channelled_pair p ν σ τ B x)
    ((hw _).sum.prod.add (hw _).sum.prod)

end QXY.Bose
