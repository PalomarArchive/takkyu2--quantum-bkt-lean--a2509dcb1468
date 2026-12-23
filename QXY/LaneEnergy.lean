module

public import QXY.LaneKeys
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge both components of the gradient once in the trace estimate. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

theorem two_ways {N : ℕ} (m : ℕ) (f : Plane → ℝ) :
    parallelCost N (layout m f) + parallelCost N (turned (layout m f)) =
      series ((lanes N).image (orderMove ∘ move m)) f := by
  have ht (p : Lane) :
      (f ((orderMove ∘ move m) p).1 - f ((orderMove ∘ move m) p).2)^2 =
        (f (move m p).2 - f (move m p).1)^2 := by
    simp only [Function.comp_apply,orderMove]
    split
    · exact sub_sq_comm ..
    rfl
  rw [series,sum_image (order_inj m).injOn]
  simp_rw [ht]
  have hu : (univ : Finset Bool) = {true,false} := by decide
  rw [lanes,sum_product,hu,sum_insert (by decide),sum_singleton]
  simp only [sum_product,parallelCost,lineWork,move,turned,layout,ite_true,Bool.false_eq_true,ite_false]

theorem lane_energy {N : ℕ} (hm : N+1 = 2*m) (f : Plane → ℝ) :
    parallelCost N (layout m f) + parallelCost N (turned (layout m f)) ≤
      series (edges (m-1)) f + series (radial m) f := by
  have hd : Disjoint (edges (m-1)) (radial m) := by
    rw [disjoint_left]
    intro e he hr
    have := (in_edges.mp he).2
    have := (in_radial.mp hr).2.1
    omega
  have hu : (lanes N).image (orderMove ∘ move m) ⊆ edges (m-1) ∪ radial m := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact move_at hm hp
  rw [two_ways,series,series,series,← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)

theorem trace_value (hm : 6 ≤ m) (f : Plane → ℝ) :
    ∃ c, variance m f c ≤ 12/7*(m:ℝ)*(series (edges (m-1)) f + series (radial m) f) := by
  let N := 2*(m-1)+1
  have hn : N+1 = 2*m := by unfold N; omega
  have ht : 11 ≤ N := by omega
  have hr : (N:ℝ)+1 = 2*m := by exact_mod_cast hn
  exact ⟨heart N (layout m f),(trace_ends (by omega : m-1+1 = m) (show N = _ from rfl)
    _).trans ((trace_square ht hr _).trans
      (mul_le_mul_of_nonneg_left (lane_energy hn _) (by positivity)))⟩

end QXY.Rings
