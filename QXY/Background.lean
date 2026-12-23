module

public import QXY.PaintSum
public import QXY.PaintWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mix arbitrary nonnegative weights on endpoint pairs and exterior windings. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n d k : ℕ}

structure Background (m n : ℕ) where
  Index : Type
  first : Index → State m n
  last : Index → State m n
  offset : Index → ℝ
  wt : Index → ℝ
  law : Weight wt

theorem phys_nn (σ τ : State m n) (s : Script n d) : 0 ≤ physical σ τ s :=
  mul_nonneg (prod_nonneg fun _ _ => path_nn ..) (bit_nn _)

theorem phys_le (σ τ : State m n) (s : Script n d) : physical σ τ s ≤ 1 :=
  (mul_le_of_le_one_right (prod_nonneg fun _ _ => path_nn ..) (bit_le _)).trans
    (prod_le_one₀ (fun _ _ => path_nn ..) fun _ _ => path_le ..)

abbrev Trial (E : Background m n) (d : ℕ) := E.Index × Script n d

variable (p : Settings) (E : Background m n)

def raw (z : Trial E d) :=
  E.wt z.1 * (law p.t z.2 * physical (E.first z.1) (E.last z.1) z.2)

def colored (B : Finset (Site n)) (z : Trial E d) :=
  E.wt z.1 * showing p (E.first z.1) (E.last z.1) B z.2

theorem raw_weight (d : ℕ) : Weight (raw (d := d) p E) := by
  unfold raw
  simp only [← mul_assoc]
  exact (E.law.pair (law_weight p.positive.le d)).test (fun _ => phys_nn ..) (fun _ => phys_le ..)

theorem colored_weight (d : ℕ) (B : Finset (Site n)) : Weight (colored (d := d) p E B) := by
  unfold colored showing
  simp only [← mul_assoc]
  exact ((E.law.pair (law_weight p.positive.le d)).test (fun _ => paint_nn ..)
    (fun _ => paint_le ..)).mask _

def nonzero (z : Trial E d) := winds (E.offset z.1) (reading z.2)

theorem colored_wind (hh : huge n k) (d : ℕ) (B : Finset (Site n)) :
    success k B * (∑' z : Trial E d, colored p E B z) ≤
      2 * ∑' z : Trial E d, colored p E B z * bit (nonzero E z) := by
  have h := (colored_weight p E d B)
  have hg := h.mask (nonzero E)
  rw [h.sum.tsum_prod,hg.sum.tsum_prod,← tsum_mul_left,← tsum_mul_left]
  refine (h.sum.prod.mul_left _).tsum_le_tsum (fun i => ?_) (hg.sum.prod.mul_left _)
  simp only [colored,nonzero,mul_assoc,tsum_mul_left]
  rw [mul_left_comm (success k B),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (show_wind p (E.first i) (E.last i) B hh (E.offset i) d) (E.law.nn i)

theorem colored_sum (hl : Large p m) (z : Trial E d) :
    (∑ B, colored p E B z) = raw p E z := by
  unfold raw colored
  rw [← mul_sum,sum_showing _ _ _ hl]

end QXY.Ray
