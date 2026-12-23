module

public import QXY.Distant
public import QXY.ReadCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the local curvature bounds and the relative weights on the finite grid. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough
namespace Sheet
variable (L : Sheet)

variable (H : L.Correct) {j : ℕ}
include H

theorem share_nat (hj : j ≤ 36) :
    Share L.strong L.weak L.wide L.slim (L.peak/10000) j := by
  change L.secondary j ≤ L.peak/10000*L.primary j
  apply le_of_mul_le_mul_right _ (L.bulk_pos H j)
  rw [mul_assoc,L.secondary_value H,L.primary_value H]
  have hb := Nat.cast_le (α:=ℝ) |>.mpr ((H.grid j (by omega)).weight hj)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hb
  norm_num only [Nat.cast_ofNat] at hb
  have hh := mul_le_mul_of_nonneg_right (tally_bounds H.weakOK j).2 (Nat.cast_nonneg (α:=ℝ) (L.second j))
  have hd := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (tally_bounds H.strongOK j).1 (Nat.cast_nonneg (α:=ℝ) (L.first j)))
    (Nat.cast_nonneg (α:=ℝ) L.peak)
  linarith only [hb,hh,hd]

theorem ray_bracket (j : ℕ) :
    (tally j L.strong:ℝ) ≤ rays L.strong j * digits j ∧
    rays L.strong j * digits j ≤ ((tally j L.strong + L.strong.length:ℕ):ℝ) := by
  rw [rays_value _ H.strongOK]
  exact tally_bounds H.strongOK j

theorem bend (hj : j ≤ 36) :
    rays L.strong ((j:ℝ)+1)*rays L.strong ((j:ℝ)-1) ≤ (5/4)*rays L.strong (j:ℝ)^2 := by
  have hh := H.grid j (by omega)
  rcases j with _|j
  · have hb := Nat.cast_le (α:=ℝ) |>.mpr (hh.start rfl)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have h₁ := (L.ray_bracket H 1).2
    have h₂ := (L.ray_bracket H 0).1
    have hx : 0 ≤ rays L.strong (↑(1:ℕ)) * digits 1 :=
      mul_nonneg (rays_nn ..) (digits_pos _).le
    have hh₁ := pow_le_pow_left₀ hx h₁ 2
    have hh₂ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h₂ radix_pos.le) 2
    apply le_of_mul_le_mul_right _ (pow_pos (digits_pos 1) 2)
    rw [Nat.cast_zero,zero_add,zero_sub,rays_even]
    simp only [Nat.cast_one,Nat.cast_zero,digits,pow_zero,pow_one] at hh₁ hh₂ ⊢
    linarith only [hb,hh₁,hh₂]
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (hh.step (by omega) hj)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at hb
  norm_num only [Nat.cast_ofNat,Nat.pred_succ] at hb
  have hp := (L.ray_bracket H (j+1+1)).2
  have hn := (L.ray_bracket H j).2
  have hc := (L.ray_bracket H (j+1)).1
  have hh₁ := mul_le_mul hp hn
    (mul_nonneg (rays_nn ..) (digits_pos _).le) (by positivity)
  have hh₂ := pow_le_pow_left₀ (by positivity) hc 2
  have hid : digits (j+1+1)*digits j = digits (j+1)^2 := by
    simp only [digits,pow_succ]
    ring
  rw [mul_mul_mul_comm,hid] at hh₁
  apply le_of_mul_le_mul_right _ (pow_pos (digits_pos (j+1)) 2)
  rw [← Nat.cast_add_one,Nat.cast_add_one (n:=j),add_sub_cancel_right]
  rw [Nat.cast_add_one (n:=j)] at hh₂
  linarith only [hb,hh₁,hh₂]

end Sheet

end QXY.Pulse
