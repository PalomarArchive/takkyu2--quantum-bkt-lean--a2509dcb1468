module

public import QXY.ProfileSheet
public import QXY.FrozenCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the uniform winding lower bound conditionally on all marked streams. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

open QXY.Pulse
variable {m n d : ℕ} (σ τ : State m n) (B : Finset (Site n)) (v : Tray n d)

def fixedLaw (r : Script n d) := showing σ τ B (pack v r)

theorem fixed_weight : Weight (fixedLaw σ τ B v) := by
  have hw := show_weight σ τ B d
  exact ⟨fun _ => hw.nn _,hw.sum.comp_injective
    (show Function.Injective (pack v) from fun r r' h =>
      congrArg Prod.snd ((splitColors n d).injective (a₁ := (v,r)) (a₂ := (v,r')) h))⟩

variable {P : Finset (Site n) → ℝ}

theorem fixed_wind (hh : Mosaic.Success P) (b : ℝ) :
    P B * (∑' s, fixedLaw σ τ B v s) ≤
      2 * ∑' s, fixedLaw σ τ B v s * bit (winds b (reading s)) := by
  apply profile_reward (U:=profile σ τ v) (fun s => trayWt v * frozen σ τ B v s)
    (need σ τ v) hh b (fixed_weight σ τ B v)
    (fun r => mul_nonneg (tray_nn v) (frozen_nn σ τ B v r))
  intro s
  rw [fixedLaw,showing,strip_identity,pack_balance _ _ B,mul_assoc]

theorem show_wind (hh : Mosaic.Success P) (b : ℝ) (d : ℕ) :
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

end QXY.Weave
