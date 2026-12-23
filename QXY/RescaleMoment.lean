module

public import QXY.MomentRebate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removing the normalization of the sampling vector. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

theorem chain_pos (hw : ∀ j, 0 < w j) (L : List I) : 0 < chain w L := by
  induction L with
  | nil => exact one_pos
  | cons i L ih => rw [chain]; exact mul_pos (hw _) ih

theorem Pattern.raw_bound (h : Pattern S b e) (hw : ∀ j, 0 < w j)
    (hi : i ∈ S) (hm : 3 ≤ m) {G : List I → ℝ} (hz : 0 ≤ z)
    (ht : ∀ L : List I, (∀ j ∈ L, j ∈ S) → 0 ≤ G L ∧ G L ≤ chain w L * z) :
    |draws S (fun _ => 1) m (fun L => mixed b i L * G L)| ≤
      (∑ j ∈ S, w j)^m * (z*tariff m) := by
  let D := ∑ j ∈ S, w j
  have hp : 0 < D := sum_pos (fun j _ => hw _) ⟨_,hi⟩
  let q := fun j => D⁻¹ * w j
  have hq : ChanceVec S q :=
    ⟨fun _ _ => mul_nonneg (by positivity) (hw _).le,by
      unfold q; rw [← mul_sum]; exact inv_mul_cancel₀ hp.ne'⟩
  let f := fun L => G L / chain w L
  have hf (L : List I) (hl : ∀ j ∈ L, j ∈ S) : 0 ≤ f L ∧ f L ≤ z :=
    ⟨div_nonneg (ht _ hl).1 (chain_pos hw _).le,
      (div_le_iff₀ (chain_pos hw _)).mpr ((ht _ hl).2.trans_eq (mul_comm ..))⟩
  have h₁ := h.mixed_bound hq hi hm hz hf
  rw [show draws S (fun _ => 1) m (fun L => mixed b i L * G L) =
    D^m * draws S q m (fun L => mixed b i L * f L) from ?_]
  · rw [abs_mul,abs_of_pos (pow_pos hp _)]
    exact mul_le_mul_of_nonneg_left h₁ (pow_pos hp _).le
  rw [← draws_scale,show (fun j => D*q j) = (fun j => w j*1) by
    funext j; simp [q,hp.ne'],draws_weight]
  refine congrArg (draws S _ m) (funext fun L => ?_)
  dsimp [f]
  have := chain_pos hw L
  field_simp

end QXY.Cascade
