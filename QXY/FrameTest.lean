module

public import QXY.WeaveWind
public import QXY.SheetGrant
public import QXY.StarGrant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Wind after averaging the background and retaining the full test of each site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

open QXY.Ray QXY.Rough QXY.Pulse
variable {m n d : ℕ} (E : Background m n)
abbrev TestGrid (d : ℕ) := E.Index × Frame n d

def scan (F : Test E) (z : TestGrid E d) := F z.1 (book z.2)
def event (z : TestGrid E d) := winds (E.offset z.1) (book z.2)

def film (z : TestGrid E d) :=
  E.wt z.1 * (law Mosaic.speed z.2 * measured (E.first z.1) (E.last z.1) z.2)

def colored (B : Finset (Site n)) (z : TestGrid E d) :=
  E.wt z.1 * showing (E.first z.1) (E.last z.1) B z.2

theorem film_weight (d : ℕ) : Weight (film (d := d) E) := by
  unfold film
  simp only [← mul_assoc]
  exact (E.law.pair (law_weight Mosaic.speed_pos.le d)).test (fun _ => measured_nn ..) (fun _ => measured_bound ..)

theorem colored_weight (d : ℕ) (B : Finset (Site n)) : Weight (colored (d := d) E B) := by
  unfold colored showing
  simp only [← mul_assoc]
  exact ((E.law.pair (law_weight Mosaic.speed_pos.le d)).test (fun _ => paint_nn ..)
    (fun _ => paint_bound ..)).mask _

theorem colored_wind {P : Finset (Site n) → ℝ} (hh : Mosaic.Success P) (d : ℕ) (B : Finset (Site n)) :
    P B * (∑' z : TestGrid E d, colored E B z) ≤
      2 * ∑' z : TestGrid E d, colored E B z * bit (event E z) := by
  have h := (colored_weight E d B)
  have hg := h.mask (event E)
  rw [h.sum.tsum_prod,hg.sum.tsum_prod,← tsum_mul_left,← tsum_mul_left]
  refine (h.sum.prod.mul_left _).tsum_le_tsum (fun i => ?_) (hg.sum.prod.mul_left _)
  simp only [colored,event,mul_assoc,tsum_mul_left]
  rw [mul_left_comm (P B),mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (show_wind (E.first i) (E.last i) B hh (E.offset i) d) (E.law.nn i)

theorem colored_sum (z : TestGrid E d) :
    (∑ B, colored E B z) = film E z := by
  unfold film colored
  rw [← mul_sum,sum_showing _ _ _]


def discount (S : Finset (Site n)) (z : TestGrid E d) :=
  (cost m n).all S (E.first z.1) (E.last z.1) (book z.2)

theorem colored_bad (hsize : Size m) (S : Finset (Site n)) (z : TestGrid E d) :
    (∑ B, colored E B z * bit (S ⊆ B)) ≤ film E z * discount E S z := by
  simp only [colored,film,mul_assoc (E.wt z.1),← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (require_bad (E.first z.1) (E.last z.1) z.2 hsize S) (E.law.nn _)

theorem layer_wind (hsize : Size m) {P : Finset (Site n) → ℝ} (hP : Cluster.AdmissibleLaw testRate Mosaic.value P)
    (hh : Mosaic.Success P)
    (hm : 0 < ∑' z : TestGrid E d, film E z)
    (he : SmallLoss (film (d := d) E) (discount E)) :
    Mosaic.value * (∑' z : TestGrid E d, film E z) ≤
      4 * ∑' z : TestGrid E d, film E z * bit (event E z) :=
  paint_wind hP (film_weight E d) (colored_weight E d) (colored_sum E) hm
    (fun _ _ => Polar.Loss.all_nn ..) (fun _ _ => Polar.Loss.all_le ..) he
    (colored_bad E hsize) (event E) (colored_wind E hh d)

end QXY.Weave
