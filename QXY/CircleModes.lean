module

public import QXY.PerimeterDFT
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A numerical lower bound for the first nontrivial eigenvalue on each square perimeter. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open Real ZMod
variable {N : ℕ} [NeZero N]

theorem char_gap (k : ZMod N) :
    Complex.normSq (stdAddChar k-1) = (2 * sin (π*k.val/N))^2 := by
  have h (k : ZMod N) :
      stdAddChar k = Complex.exp (((2*(π*k.val/N):ℝ):ℂ)*Complex.I) := by
    have he := stdAddChar_coe (N := N) (k.val:ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_natCast] at he
    rw [he]
    push_cast
    congr 1
    ring
  rw [Complex.normSq_sub,Complex.normSq_one,map_one,mul_one,
    Complex.normSq_eq_norm_sq,show ‖stdAddChar k‖ = 1 from Circle.norm_coe _,h,
    Complex.exp_ofReal_mul_I_re,Real.cos_two_mul]
  nlinarith [sin_sq_add_cos_sq (π*k.val/N)]

theorem mode_angle {k : ZMod N} (h : k ≠ 0) :
    sin (π/N) ≤ sin (π*k.val/N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos _
  have hk : (1:ℝ) ≤ k.val := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero k).mp h)
  have hu : (k.val:ℝ)+1 ≤ N := by exact_mod_cast k.val_lt
  have hl : -(π / 2) ≤ π/N := le_trans (b:=0) (by have := pi_pos; linarith) (by positivity)
  rcases le_total (π*k.val/N) (π/2) with h'|h'
  · exact sin_le_sin_of_le_of_le_pi_div_two hl h'
      (div_le_div_of_nonneg_right (by nlinarith [pi_pos]) hn.le)
  rw [← sin_pi_sub (π*k.val/N)]
  apply sin_le_sin_of_le_of_le_pi_div_two hl (by linarith)
  rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hn]
  nlinarith [pi_pos]

omit [NeZero N] in
theorem fundamental (h : 16 ≤ N) : (622/100:ℝ)/N ≤ 2*sin (π/N) := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast h
  have hx : 0 ≤ π/N := by positivity
  have ht : π/N ≤ 1/5 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < N)]
    linarith [pi_lt_d2]
  have hc : (622/100:ℝ)/N ≤ 2*(1-(1/5)^2/6)*(π/N) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [pi_gt_d2]) (by positivity)
  have ht' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx ht 2) hx
  linarith [sin_ge_sub_cube hx]

theorem ring_frequency (h : 16 ≤ N) {k : ZMod N} (hk : k ≠ 0) :
    ((622/100:ℝ)/N)^2 ≤ Complex.normSq (stdAddChar k-1) := by
  rw [char_gap]
  exact pow_le_pow_left₀ (by positivity) ((fundamental h).trans
    (mul_le_mul_of_nonneg_left (mode_angle hk) (by norm_num))) _

end QXY.Rings
