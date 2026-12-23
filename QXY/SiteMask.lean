module

public import QXY.Restore
public import QXY.PaintSum
public import QXY.ProbeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact mask expansion with a joint failure budget on the marked grid. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse

variable {m n d : ℕ} (σ τ : State m n) (B : Finset (Site n)) (s : Frame n d)

def label (x : Site n) :=
  if x ∈ B then spoil σ τ x s else ready σ τ x s

def paint := ∏ x, label σ τ B s x
def showing := law 3 s * paint σ τ B s * bit (balanced σ τ s)

theorem paint_nn : 0 ≤ paint σ τ B s := by
  refine prod_nonneg fun x _ => ?_
  rw [label]; split
  · exact spoil_nn ..
  exact ready_nn ..

theorem paint_bound : paint σ τ B s ≤ volumeLimit^Fintype.card (Site n) := by
  rw [paint,← card_univ,← prod_const]
  refine prod_le_prod₀ (fun x _ => ?_) fun x _ => ?_
  · rw [label]; split
    · exact spoil_nn ..
    exact ready_nn ..
  refine le_trans ?_ (total_bound σ τ x s)
  rw [label,total]; split
  · exact le_add_of_nonneg_right (ready_nn ..)
  exact le_add_of_nonneg_left (spoil_nn ..)

theorem show_weight (d : ℕ) : Weight (showing (d := d) σ τ B) :=
  ((law_weight (by norm_num : (0:ℝ)≤3) d).test (paint_nn σ τ B) (paint_bound σ τ B)).mask _

theorem sum_showing :
    (∑ D, showing σ τ D s) = law 3 s * measured σ τ s := by
  unfold showing measured paint label
  rw [← sum_mul,← mul_sum,sum_select (fun x => spoil σ τ x s) (fun x => ready σ τ x s)]
  rw [mul_assoc]; rfl

def defect (σ τ : State m n) (s : Frame n d) (x : Site n) :=
  (lapse m n).value σ τ (book s) x

theorem require_bad (hm : Polar.Tall m) (S : Finset (Site n)) :
    (∑ D, showing σ τ D s * bit (S ⊆ D)) ≤
      law 3 s * measured σ τ s * ∏ x ∈ S, defect σ τ s x := by
  by_cases h : balanced σ τ s
  · simp only [showing,bit_true h,mul_one,measured,paint,label,mul_assoc,← mul_sum]
    rw [select_subset (fun x => spoil σ τ x s) (fun x => ready σ τ x s)]
    apply mul_le_mul_of_nonneg_left _ ((law_weight (by norm_num : (0:ℝ)≤3) d).nn s)
    have he : (∏ x ∈ S, defect σ τ s x) = ∏ x, if x ∈ S then defect σ τ s x else 1 := by
      rw [prod_ite_mem,univ_inter]
    rw [he,← prod_mul_distrib]
    refine prod_le_prod₀ ?_ ?_
    · intro x _
      split
      · exact spoil_nn ..
      exact total_nn ..
    intro x _
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx,ite_eq_left hx,defect,mul_comm]
      exact local_failure σ τ x s hm
    rw [ite_eq_right hx,ite_eq_right hx,mul_one]
    exact le_rfl
  simp [showing,measured,bit_false h]

end QXY.Mark
