module

public import QXY.LineDual
public import QXY.DoubleLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cycle Poincaré bound on a line and on row averages. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m r h i j k N : ℕ} {a b c t z : ℝ} {f g : ℕ → ℝ}

theorem line_variance (hN : 11 ≤ N) (v : ℕ → ℝ) :
    ∑ i ∈ range N, (v i-lineMean N v)^2 ≤
      (2*N/(622/100):ℝ)^2 * lineWork (N-1) v := by
  have ht : 0 < N := by omega
  have : NeZero N := ⟨ht.ne'⟩
  have he : mean (reflected N v) = lineMean N v := by
    rw [mean,lineMean,show ∑ i, reflected N v i = 2*∑ i ∈ range N, v i from
      reflected_sum (fun z => z)]
    push_cast
    field_simp
  have h := centered_gap (show 16 ≤ 2*N by omega) (reflected N v)
  rw [he,reflected_grad,reflected_sum (fun z => (z-lineMean N v)^2)] at h
  push_cast at h
  unfold lineWork
  field_simp at h ⊢
  linarith only [h]

theorem diff_of_means (hp : 0 < N) (u v : ℕ → ℝ) :
    (N:ℝ)*(lineMean N u - lineMean N v)^2 ≤ ∑ i ∈ range N, (u i - v i)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun i => u i - v i)
  simp only [one_pow,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one,sum_sub_distrib] at h
  rw [lineMean,lineMean,← sub_div]
  field_simp
  linarith only [h]

def parallelCost (N : ℕ) (V : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range N, lineWork (N+1) (V (i+1))

def interiorMeans (N : ℕ) (V : ℕ → ℕ → ℝ) (j : ℕ) :=
  lineMean N (fun i => V (i+1) (j+1))

theorem interior_work (hp : 0 < N) (V : ℕ → ℕ → ℝ) :
    (N:ℝ)*lineWork (N-1) (interiorMeans N V) ≤ parallelCost N V := by
  rw [lineWork,mul_sum]
  refine (sum_le_sum (s:=range (N-1)) (fun j _ =>
    diff_of_means hp (fun i => V (i+1) (j+1+1)) (fun i => V (i+1) (j+1)))).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [lineWork,sum_range_succ']
  refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N 1)) (fun _ _ _ => sq_nonneg _)

theorem interior_variation (hN : 11 ≤ N) (hm : (N:ℝ)+1 = 2*m) (V : ℕ → ℕ → ℝ) :
    17/5 * ∑ j ∈ range N, (interiorMeans N V j-lineMean N (interiorMeans N V))^2 ≤
      5/7*(m:ℝ)*parallelCost N V := by
  have hp : (0:ℝ) ≤ N := by positivity
  have hu : 0 ≤ parallelCost N V := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left (line_variance hN _) (by norm_num : (0:ℝ)≤17/5)).trans ?_
  have ht := mul_le_mul_of_nonneg_left (interior_work (by omega : 0 < N) V) hp
  linarith only [ht,hu,mul_nonneg hp hu,congrArg (fun a => a * parallelCost N V) hm]

end QXY.Rings
