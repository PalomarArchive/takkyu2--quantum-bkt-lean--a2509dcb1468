module

public import QXY.FrozenCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the conditional winding bound over the three frozen streams. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse
variable {m n d : ℕ} (σ τ : State m n) (B : Finset (Site n)) (v : Tray n d)

variable {P : Finset (Site n) → ℝ}

theorem fixed_wind (hh : Polar.Prize P) (b : ℝ) :
    P B * (∑' s, fixedLaw σ τ B v s) ≤
      2 * ∑' s, fixedLaw σ τ B v s * bit (winds b (reading s)) := by
  have h := fixed_push σ τ B v
  have hw := fixed_weight σ τ B v
  have hd := h.weight hw
  have ht := (hd.mask (moved b)).sum
  have he : (∑' s, fixedLaw σ τ B v s * bit (winds b (reading s))) =
      ∑' y, dressed σ τ B v y * bit (moved b y) := by
    simpa only [moved_eq] using h.integrate (g := fun y => bit (moved b y))
      (hw.mask (fun s => moved b (strip B s,free B s))).sum
  rw [he,← (shift_series hw.sum.hasSum h).tsum_eq,hd.sum.tsum_prod,ht.tsum_prod,
    ← tsum_mul_left,← tsum_mul_left]
  exact (hd.sum.prod.mul_left _).tsum_le_tsum
    (fun r => fixed_dressed_wind σ τ B v r hh b) (ht.prod.mul_left _)

theorem show_wind (hh : Polar.Prize P) (b : ℝ) (d : ℕ) :
    P B * (∑' s : Frame n d, showing σ τ B s) ≤
      2 * ∑' s : Frame n d, showing σ τ B s * bit (winds b (book s)) := by
  let e := splitColors n d
  have h := show_weight σ τ B d
  have ha := e.summable_iff.mpr h.sum
  have hb := e.summable_iff.mpr (h.mask (fun s => winds b (book s))).sum
  rw [← e.tsum_eq,← e.tsum_eq (fun s => showing σ τ B s * bit (winds b (book s)))]
  simp only [Function.comp_def] at ha hb
  rw [ha.tsum_prod,hb.tsum_prod,← tsum_mul_left,← tsum_mul_left]
  refine (ha.prod.mul_left _).tsum_le_tsum (fun w => ?_) (hb.prod.mul_left _)
  have he (r : Script n d) : winds b (book (e (w,r))) ↔ winds (trayWind w+b) (reading r) := by
    change winds b (book (pack w r)) ↔ _
    rw [winds,winds,wind_pack,add_assoc]
  simp only [he]
  exact fixed_wind σ τ B w hh (trayWind w+b)

end QXY.Mark
