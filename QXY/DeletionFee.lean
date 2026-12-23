module

public import QXY.CutoffNumbers
public import QXY.Soft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two rational endpoint checks and a chord bound certify every intermediate size. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

namespace Field

variable (F : Field I) {R : ℝ}

theorem exp_small_end : Real.exp (79/1000) ≤ 1084/1000 := by
  refine exp_fence (k := 16) (by decide) ?_ ?_ ?_ <;> norm_num

theorem exp_large_end : Real.exp (541/1000) ≤ 1725/1000 := by
  refine exp_fence (k := 128) (by decide) ?_ ?_ ?_ <;> norm_num

theorem chord (hl : 352 ≤ a) (hr : a ≤ 1230) :
    1/2*Real.exp (fee a)*a ≤ a-159 := by
  let t := (a-352)/878
  have ht : 0 ≤ t := by unfold t; linarith
  have hv : t ≤ 1 := by unfold t; linarith
  have hx : (1-t)*352+t*1230 = a := by unfold t; ring
  have hh : fee a ≤ (1-t)*(79/1000)+t*(541/1000) := by
    have hd : 0 < 1-(7/40+a/3200)^2 := by nlinarith
    rw [fee,toll,← div_eq_mul_inv,div_le_iff₀ hd]
    rw [← hx]
    have h₂ : t^2 ≤ t := by nlinarith
    have h₃ : t^3 ≤ t := by nlinarith [mul_le_mul_of_nonneg_left h₂ ht]
    linarith only [ht,hv,h₂,h₃]
  have he := (Real.exp_le_exp.mpr hh).trans (convexOn_exp.2 (Set.mem_univ _)
    (Set.mem_univ _) (sub_nonneg.mpr hv) ht (sub_add_cancel ..))
  simp only [smul_eq_mul] at he
  have hh' := he.trans (add_le_add (mul_le_mul_of_nonneg_left exp_small_end (sub_nonneg.mpr hv))
    (mul_le_mul_of_nonneg_left exp_large_end ht))
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 1/2)) (by linarith : 0 ≤ a)) ?_
  rw [← hx]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hv)]

theorem removed (hn : F.narrow) (hs : S.card ≤ 1230) (hi : i ∈ S) :
    F.weight (S.erase i) ≤ Real.exp (fee S.card) * F.weight S := by
  have h₁ : (S.card:ℝ) ≤ 1230 := by exact_mod_cast hs
  have hp : (S.card:ℝ)*F.h ≤ S.card/3200 := by
    linarith [mul_le_mul_of_nonneg_left hn.2 (Nat.cast_nonneg (α:=ℝ) S.card)]
  have hc : |F.c|+S.card/3200 ≤ 7/40 + S.card/3200 := by linarith [hn.1]
  have hr : 7/40+(S.card:ℝ)/3200 < 1 := by linarith
  have hk : (((S.erase i).card:ℝ)+1) = S.card := by
    exact_mod_cast (card_erase_add_one hi)
  have hu := F.jump_cost (S := ∅) (B := S.erase i) (by norm_num : (1:ℝ) ≤ 1) hr
    (disjoint_empty_left _) (by simpa [hk] using hp) hc (notMem_empty _) (notMem_erase i S)
  have hm := hu.eval le_rfl (Subset.refl _)
  rw [empty_union,deltaOn,insert_erase hi,abs_le] at hm
  have ht : |F.c|+S.card*(F.h*1:ℝ) ≤ 7/40+S.card/3200 := by linarith
  have ht' : |F.c|+(S.erase i).card*(F.h*1:ℝ) ≤ 7/40+S.card/3200 := by
    linarith [congrArg (· * F.h) hk,F.nn]
  rw [F.log_prod le_rfl hr ht',F.log_prod le_rfl hr ht,← Real.exp_add,Real.exp_le_exp]
  unfold logValue at hm
  unfold fee
  linarith [hm.1]

end Field

end QXY.Mark
