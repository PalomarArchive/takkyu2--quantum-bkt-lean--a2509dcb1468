module

public import QXY.StarQuota
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common allowance controls all four signed clear differences at a site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}

theorem accepted_diff {X : Endpoint} {z : Duo d} (he : X.accept z ≠ 0)
    (hp : 16 ≤ X.space) (a b : TypeArc n) (ht : 0 ≤ u.time) (hu : u.time < 1) :
    |err a z.1 u - err b z.2 u| ≤ X.space := by
  rcases X.permits he with hg|hg
  · exact raw_error a b _ _ ht hu hg.1 hg.2
  exact (twin_error hg a b ht hu).trans hp

theorem granted_diff (h : grants σ τ x s ≠ 0) (hu : u ∈ events s) (ha : a ∈ half x true) :
    |flowError s u a clear - flowError s u (rev a) clear| ≤ space σ τ x s := by
  have he := grant_active h ha
  have hp : 16 ≤ (cardAt σ τ s x).space := (grant_guard h).2
  obtain ⟨ht,hv⟩ := time_range hu
  rcases a with ⟨e,b⟩
  cases b
  · exact accepted_diff he hp ((e,false),clear) ((e,true),clear) ht hv
  rw [abs_sub_comm]
  exact accepted_diff he hp ((e,false),clear) ((e,true),clear) ht hv

theorem granted_clear (h : grants σ τ x s ≠ 0) (hu : u ∈ events s) :
    |∑ a, jump x a*flowError s u a clear| ≤ 4*space σ τ x s := by
  rw [jump_split,reverse_half,sum_image (Function.Involutive.injective rev_rev).injOn,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b:=∑ _a ∈ half x true, space σ τ x s) ?_
    (by rw [sum_const,half_card,nsmul_eq_mul,Nat.cast_ofNat]))
  exact sum_le_sum fun _ ha => granted_diff h hu ha

def darkLimit (x : Site n) (s : Frame n d) :=
  (↑(max (unlit x true s) (unlit x false s)):ℝ)

theorem granted_dark (x : Site n) (hu : u ∈ events s) (b : Bool) :
    -darkLimit x s*u.time ≤ ∑ a ∈ half x b, night s u a ∧
    ∑ a ∈ half x b, night s u a ≤ darkLimit x s*(1-u.time) := by
  have hh : (unlit x b s:ℝ) ≤ darkLimit x s := by
    unfold darkLimit
    cases b
    · exact_mod_cast le_max_right ..
    exact_mod_cast le_max_left ..
  unfold unlit at hh
  rw [Nat.cast_sum] at hh
  have hl := sum_le_sum (s:=half x b) fun a _ => (dark_error s u a).1
  have hr := sum_le_sum (s:=half x b) fun a _ => (dark_error s u a).2
  simp only [← sum_mul,sum_neg_distrib] at hl hr
  obtain ⟨ht,hv⟩ := time_range hu
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right hh ht]
  linarith only [hr,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hv.le)]

end QXY.Weave
