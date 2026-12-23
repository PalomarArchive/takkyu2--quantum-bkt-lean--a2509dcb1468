module

public import QXY.FirstCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic insertion bound localized to the active letters of each orientation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}

def errorBase (a R : ℝ) := curvature a / 2 * R^2 + remainderPrice a R
def errorTop (a R : ℝ) := 2*riseRate a*R + 3*(curvature a / 2)*R^2 + remainderPrice a R

theorem Window.second_low (h : Window T d w f b) (F : Mark.Field I)
    (i : I) (hR : ((∑ j ∈ T, w j)+1)*F.h ≤ R) :
    -(3*R^2) ≤ secondPart F i T f b := by
  let W := ∑ j ∈ T, w j
  have hp : 0 ≤ W := sum_nonneg fun j hj => zero_le_one.trans (h.ge _ hj)
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun j hj =>
    mul_nonneg (h.pos hj) (sq_nonneg (F.a j i))))
  have hr : W * F.h ≤ R := by unfold W; linarith only [hR,F.nn]
  have hg := pow_le_pow_left₀ (mul_nonneg hp F.nn) hr 2
  refine le_trans (b:=W*W*(-3*F.h^2)) (by linarith only [hg]) ?_
  unfold W
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun k hk => ?_
  exact (mul_le_mul_of_nonpos_right (h.cap hj hk) (by nlinarith [sq_nonneg F.h])).trans
    (mul_le_mul_of_nonneg_left (triple_floor ..) (h.pair_pos hj hk))

theorem Reads.log_delta (h : Reads T q w r 1) (F : Mark.Field I) (hi : i ∉ T ∪ B) :
    avg T.powerset q (fun A => deltaOn F.logValue i (A ∪ B)) =
      logAmp F.c - riseRate F.c * linearPart F i (T ∪ B) (oneAt T B q) -
      curvature F.c/2 * secondPart F i (T ∪ B) (oneAt T B q) (twoAt T B q) -
      avg T.powerset q (fun A => deltaOn (third F) i (A ∪ B)) := by
  rw [← linear_eval hi,← second_eval hi,← h.avg_const (logAmp F.c),
    ← avg_mul,← avg_mul,← avg_sub,← avg_sub,← avg_sub]
  refine avg_congr fun A hA => ?_
  exact delta_poly F fun he => hi (union_subset_union (mem_powerset.mp hA) (Subset.refl _) he)

theorem rise_abs (hc : |F.c| ≤ a) (ha : a < 1) : |riseRate F.c| ≤ riseRate a := by
  rw [riseRate,coeff_abs (hc.trans_lt ha)]
  exact rate_mono (abs_nonneg _) hc ha

theorem curv_range (hc : |F.c| ≤ a) (ha : a < 1) :
    0 ≤ curvature F.c ∧ curvature F.c ≤ curvature a := by
  rw [curved_abs (hc.trans_lt ha)]
  exact ⟨coeff_pos (abs_nonneg _) (hc.trans_lt ha) _,curved_mono (abs_nonneg _) hc ha⟩

theorem Reads.log_interval (h : Reads T q w r 1) (hw : ∀ j, 1 ≤ w j) (hr : 0 ≤ r)
    (hr' : r ≤ 2) (ht : Chronology F S t e) (hs : insert i T ∪ B ⊆ S)
    (hi : i ∉ T ∪ B) (hR : F.h * ∑ j ∈ S, w j ≤ R)
    (hc : |F.c| ≤ a) (ha : a+R < 1) :
    logAmp F.c - errorBase a R - 2*riseRate a*F.h*(∑ j ∈ opposite S e i, w j) ≤
      avg T.powerset q (fun A => deltaOn F.logValue i (A ∪ B)) ∧
    avg T.powerset q (fun A => deltaOn F.logValue i (A ∪ B)) ≤
      logAmp F.c + errorTop a R := by
  have H := h.slice hw ht hs hi hR
  have h₁ := H.higher_bound hc ha
  rw [mul_one] at h₁
  have hu : T ∪ B ⊆ S := by rw [insert_union] at hs; exact (insert_subset_iff.mp hs).2
  have hn : ((∑ j ∈ T ∪ B, w j)+1)*F.h ≤ R := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (retained_room hi (by rwa [← insert_union]) hw) F.nn).trans hR
  have H' := h.window hw B hr hr'
  have hh : a < 1 := by linarith [H.width]
  have h₂ := H'.second ht H.site hu hn
  have h₃ := H'.second_low F i hn
  have hz (j) (_ : j ∈ S) := zero_le_one.trans (hw j)
  have h₄ := (H'.linear ht H.site hu).trans (mul_le_mul_of_nonneg_left
    (opp_mono hu hz i e) (by linarith [F.nn]))
  have h₅ := mul_le_mul (rise_abs hc hh) h₄ (abs_nonneg _) ((abs_nonneg _).trans (rise_abs hc hh))
  rw [← abs_mul,abs_le] at h₅
  have h₆ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (opp_sub S e i) (fun j hj _ => hz j hj)) F.nn
  have h₇ := mul_le_mul_of_nonneg_left (h₆.trans hR) ((abs_nonneg _).trans (rise_abs hc hh))
  obtain ⟨hx,hy⟩ := curv_range hc hh
  rw [h.log_delta F hi,errorBase,errorTop]
  rw [abs_le] at h₁
  constructor <;> linarith only [h₅,h₇,h₁,mul_le_mul_of_nonneg_left h₂ hx,
    mul_le_mul_of_nonneg_left h₃ hx,mul_le_mul_of_nonneg_right hy (sq_nonneg R)]

end QXY.Cascade
