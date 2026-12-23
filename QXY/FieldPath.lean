module

public import QXY.EventCloud
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the exact matrix element from the finite field at distinct timestamps. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {m n d : ℕ} {x : Site n} {σ τ : State m n}

variable {I : Type} [Fintype I] {s : Schedule d I} {u v : Event I}

theorem hit_jump {a : Arc n} (ha : hit x a) :
    jump x a/2 = bit (x = src a) - 1/2 := by
  rcases ha with rfl|rfl <;>
    norm_num [jump,bit,src_ne_dst,(src_ne_dst a).symm]

theorem phase_hop (p : I → Arc n) (hs : Separate s) (hu : u ∈ events s)
    (hx : hit x (p u.label)) (hc : ((σ x).val:ℝ) + changeAt p x s = (τ x).val) :
    (phase σ τ x).atHop (markTime p u) (inc x (cloud p s)) =
      ((σ x).val + previous p x s u + bit (x = src (p u.label)) - cap m)/cap m := by
  simp only [Field.atHop,phase,advance_sum m p x hs hu,hit_jump hx,← add_div]
  congr 1
  linarith [show cap m = spin m+1/2 by rfl]

theorem amp_center (m : ℕ) (v : ℝ) :
    Real.sqrt (1 - ((v-cap m)/cap m)^2) = amp m v := by
  rw [show 1 - ((v-cap m)/cap m)^2 = v*(2*cap m-v)/cap m^2 by
    have := cap_pos m; field_simp; ring]
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (cap_pos _).le]
  rfl

theorem recover_path {t : Script n d} (hs : Separate t) (h : Fits σ τ t) (x : Site n) :
    (phase σ τ x).weight (inc x (cloud id t)) = path m x t (σ x).val := by
  rw [Field.weight,inc,prod_filter,cloud,prod_image (hs.inj id)]
  have he (u : Event (Arc n)) (hu : u ∈ events t) :
      (if hit x (markTime id u).2 then
        Real.sqrt (1 - (phase σ τ x).atHop (markTime id u) (inc x (cloud id t)) ^ 2)
        else 1) = unitAt m x u.label ((σ x).val + before x t u) := by
    by_cases ha : hit x u.label
    · rw [ite_eq_left (show hit x (markTime id u).2 from ha),
        phase_hop id hs hu ha (h x),amp_center,unitAt,ite_eq_left ha]
      rfl
    exact (ite_eq_right (show ¬hit x (markTime id u).2 from ha)).trans
      (by simp [unitAt,ha])
  change (∏ u ∈ events t, if hit x (markTime id u).2 then
      Real.sqrt (1 - (phase σ τ x).atHop (markTime id u) (inc x (cloud id t)) ^ 2) else 1) = _
  rw [prod_congr rfl he,events,prod_image (toEvent_inj t).injOn,Fintype.prod_sigma]
  rfl

end QXY.Mark
