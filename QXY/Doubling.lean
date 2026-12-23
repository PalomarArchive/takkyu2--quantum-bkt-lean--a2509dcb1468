module

public import QXY.Sector
public import QXY.RatioProduct
import Mathlib.Tactic.Linarith

/-! The sharp square-loss recursion at the quarter twist. -/

@[expose] public section
noncomputable section

open Classical Filter Topology

namespace QXY

variable {m n p : ℕ} {c : ℝ}

theorem totalW_limit (hc : 0 ≤ c) (m n p : ℕ) :
    Tendsto (fun k => totalW m p k c (side n)) atTop (𝓝 (freeZ m c n p)) := by
  simpa only [totalW,zero_mul,Real.cos_zero,mul_one,freeZ] using flux_limit hc m n p 0

theorem diff_loss (m : ℕ) (c : ℝ) (n p : ℕ) :
    freeZ m c n p - boxZ m c n p (Real.pi/2) 0 =
      freeZ m c n p * dropX m c n p := by
  rw [dropX,mul_sub,mul_one,mul_div_cancel₀ _ (freeZ_pos ..).ne']

theorem square_loss (hc : 0 ≤ c) (hn : Even (side n)) (m p : ℕ) :
    2 * ratio m c n p * dropX m c (twice n) p ≤ dropX m c n p ^ 2 := by
  have h := le_of_tendsto_of_tendsto' ((fluxLoss_limit hc m (twice n) p).const_mul 2)
    ((fluxLoss_limit hc m n p).pow 2)
    (fun k => by rw [side_twice]; exact fluxLoss_double hn m p k c)
  rw [diff_loss,diff_loss,mul_pow] at h
  rw [ratio,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (pow_pos (freeZ_pos ..) 2),mul_comm (_^2)]
  linarith only [h]

theorem double_loss_square (hc : 0 ≤ c) (hn : Even (side n)) (m : ℕ) :
    doubleRatio m c n * dropX m c (twice n) (twice n) ≤ dropX m c n n ^ 2 := by
  have h := ratio_dropY_linear hc m n (twice n)
  rw [dropY_swap,dropY_swap] at h
  rw [doubleRatio,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (ratio_pos ..).le).trans ?_
  linarith only [square_loss hc hn m n]

theorem double_alpha (hc : 0 ≤ c) (hn : Even (side n)) (h : dropX m c n n ≤ alpha) :
    alpha * dropX m c (twice n) (twice n) ≤ dropX m c n n ^ 2 :=
  (mul_le_mul_of_nonneg_right (doubleRatio_alpha hc h) (dropX_range hc ..).1).trans
    (double_loss_square hc hn m)

end QXY
