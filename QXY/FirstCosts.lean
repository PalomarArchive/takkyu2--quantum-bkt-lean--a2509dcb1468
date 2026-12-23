module

public import QXY.PairFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Opposite signs are the only letters charged at first order. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}

def opposite (S : Finset I) (e : I → ℝ) (i : I) := S.filter (fun j => e j ≠ e i)

theorem opp_sub (S : Finset I) (e : I → ℝ) (i : I) : opposite S e i ⊆ S := filter_subset ..

theorem opp_mono (hs : T ⊆ S) (hf : ∀ j ∈ S, 0 ≤ w j) (i : I) (e : I → ℝ) :
    ∑ j ∈ opposite T e i, w j ≤ ∑ j ∈ opposite S e i, w j :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
    (fun j hj _ => hf j (mem_filter.mp hj).1)

theorem retained_room (hi : i ∉ T) (hs : insert i T ⊆ S) (hw : ∀ j, 1 ≤ w j) :
    (∑ j ∈ T, w j) + 1 ≤ ∑ j ∈ S, w j := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => zero_le_one.trans (hw j)))
  rw [sum_insert hi,add_comm]
  exact add_le_add (hw i) le_rfl

theorem swing_cancel (h : Chronology F S t e) (hi : i ∈ S) (hj : j ∈ S) (he : e j = e i) :
    F.a i j + F.a j i = 0 := by
  rcases lt_trichotomy (t j) (t i) with ht|ht|ht
  · rw [(h.early _ hi _ hj ht).1,(h.early _ hi _ hj ht).2,he]
    ring
  · rw [h.ht hj hi ht,F.zero,zero_add]
  rw [(h.early _ hj _ hi ht).1,(h.early _ hj _ hi ht).2,he]
  ring

theorem Window.linear (h : Window T d w f b) (hc : Chronology F S t e)
    (hi : i ∈ S) (ht : T ⊆ S) :
    |linearPart F i T f| ≤ 2*F.h*∑ j ∈ opposite T e i, w j := by
  let g := fun j => f j * (F.a i j + F.a j i)
  have hh : linearPart F i T f = ∑ j ∈ opposite T e i, g j := by
    symm
    refine sum_subset (opp_sub ..) fun j hj hn => ?_
    unfold g
    rw [swing_cancel hc hi (ht hj) (by by_contra he; exact hn (mem_filter.mpr ⟨hj,he⟩)),mul_zero]
  rw [hh,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  have hv := (mem_filter.mp hj).1
  unfold g
  rw [abs_mul,abs_of_nonneg (h.pos hv),mul_comm (2*F.h)]
  exact mul_le_mul (h.single _ hv).2 ((abs_add_le ..).trans
    (by linarith only [F.abs i j,F.abs j i])) (abs_nonneg _) (zero_le_one.trans (h.ge _ hv))

theorem Window.second (h : Window T d w f b) (hc : Chronology F S t e)
    (hi : i ∈ S) (ht : T ⊆ S) (hR : ((∑ j ∈ T, w j)+1)*F.h ≤ R) :
    secondPart F i T f b ≤ R^2 := by
  let W := ∑ j ∈ T, w j
  have hp : 0 ≤ W := sum_nonneg fun j hj => zero_le_one.trans (h.ge _ hj)
  have hh : (∑ j ∈ T, ∑ k ∈ T, b j k * triple F i j k) ≤ W*W*F.h^2 := by
    unfold W
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun k hk => ?_
    exact (mul_le_mul_of_nonneg_left (hc.ordered i hi j (ht hj) k (ht hk))
      (h.pair_pos hj hk)).trans (mul_le_mul_of_nonneg_right (h.cap hj hk) (sq_nonneg _))
  have hg : (∑ j ∈ T, f j * F.a j i^2) ≤ W*F.h^2 := by
    unfold W
    rw [sum_mul]
    refine sum_le_sum fun j hj => mul_le_mul (h.single _ hj).2 ?_ (sq_nonneg _)
      (zero_le_one.trans (h.ge _ hj))
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (F.abs j i) _
  refine (add_le_add hh hg).trans ?_
  have hr : 0 ≤ (W+1)*F.h := mul_nonneg (by linarith) F.nn
  refine le_trans ?_ (pow_le_pow_left₀ hr hR _)
  linarith only [mul_nonneg hp (sq_nonneg F.h),sq_nonneg F.h]

end QXY.Cascade
