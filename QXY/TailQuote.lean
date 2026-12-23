module

public import QXY.TailCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A dyadic change of radii pays for a quadratic drop in the replacement probability. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}
variable {M : Ground n} {U V : Device} {E K : ℝ} {t : Chance} {P : Finset (Site n) → ℝ}
variable {G : Rules}
variable {a u a' u' w g E' K' : ℝ} {H : ℕ} {C : Ground n → Prop}
variable {Z q L : ℝ} {p : ℕ} {v : ℕ → ℝ} {l : ℕ}

theorem gap_max {r : ℝ} (hr : 5 ≤ r) : gapFee r ≤ 26/100 := by
  have hp : 0 < r := by linarith
  unfold gapFee
  field_simp
  obtain ⟨c,hc,rfl⟩ := exists_nonneg_add_of_le hr
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem tail_cash (hr : 5 ≤ r) (hz : 85 ≤ Z) (hl : 12 ≤ l) :
    31/10*8*((↑(2*l+7:ℕ):ℝ)+3) ≤ Z*(24/19*(l*(69/100):ℝ)-gapFee r) := by
  have ht : (12:ℝ) ≤ l := by exact_mod_cast hl
  have he := gap_max (show (5:ℝ) ≤ r by exact_mod_cast hr)
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (by linarith))
  linarith

theorem width_lower (hl : 12 ≤ l) : 4096 ≤ 2^l :=
  le_trans (by decide : 4096 ≤ (2:ℕ)^12) (Nat.pow_le_pow_right (by decide) hl)

theorem tail_ticket (l : ℕ) :
    (Rough.ticket (2*l+7)).prob = 1/(128*((↑(2^l:ℕ):ℝ)^2)) := by
  change ((2:ℝ)^(2*l+7))⁻¹ = _
  rw [pow_add,mul_comm 2 l,pow_mul]
  push_cast
  ring

theorem Terms.late (ht : Terms C g Z t) (hr : 5 ≤ r) (hl : 12 ≤ l)
    (he : E ≤ ceiling ↑(2^l:ℕ)) (hk : K ≤ (r:ℝ)/2)
    (hn : 2*(2^l*r) < side n) (hm : C M) (hc : Control n D E K U) :
    Available M U r (2^l*r) (ticket (2*l+7)) := by
  have hp := width_lower hl
  have hh : r < 2^l*r := lt_mul_of_one_lt_left (by omega) (by omega)
  have hx := tail_cash hr ht.rate hl
  have ht' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ht.lane hn (by omega) hh (by omega) hm hc (q:=(l*(69/100):ℝ)) (wedge_smooth (by omega) _) ?_ ?_ ?_
  · push_cast
    rw [mul_div_cancel_right₀ _ ht'.ne',Real.log_pow]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
  · refine le_trans ?_ hx
    have hv : E ≤ 31/10 := he.trans (sub_le_self _ (by positivity))
    gcongr
  refine le_trans ?_ hx
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ)≤9))
    (by positivity)).trans ?_
  field_simp
  norm_num

end QXY.Cluster
