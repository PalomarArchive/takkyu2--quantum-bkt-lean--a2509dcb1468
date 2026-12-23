module

public import QXY.TrayPush
public import QXY.PaintWind
public import QXY.TargetWind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Condition the active colors on all remaining clocks and both boundary configurations. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse
variable {m n d : ℕ} (σ τ : State m n) (B : Finset (Site n)) (v : Tray n d) (r : Script n d)

def need (x : Site n) :=
  ((τ x).val:ℝ) - (σ x).val - trayChange v x - delta x r

theorem pack_balance :
    balanced σ τ (pack v r) ↔
      Charges (need σ τ v (strip B r)) (realFlow (free B r)) := by
  unfold balanced Charges
  refine forall_congr' fun x => ?_
  change ((σ x).val:ℝ) + changeAt Prod.fst x (pack v r) = (τ x).val ↔ _
  rw [change_pack,← source_net x r,net_split B,map_add,source_net]
  unfold need
  constructor <;> intro h <;> linarith

def dressed (y : Script n d × Current n) :=
  remaining B y.1 * (trayWt v * frozen σ τ B v y.1) *
    streamWeight B (need σ τ v y.1) (fun _ => targetMass) y.2

def fixedLaw (r : Script n d) := showing σ τ B (pack v r)

theorem fixed_push :
    Push (fixedLaw σ τ B v) (fun s => (strip B s,free B s)) (dressed σ τ B v) := by
  let g (y : Script n d × Current n) := (trayWt v * frozen σ τ B v y.1) *
    bit (Charges (need σ τ v y.1) (realFlow y.2))
  have hs : fixedLaw σ τ B v = fun s => activeLaw B s * g (strip B s,free B s) := by
    funext s
    rw [fixedLaw,showing,strip_identity,pack_balance _ _ B,mul_assoc]
  have ht : dressed σ τ B v = fun y => distributed B y * g y := by
    funext y
    unfold dressed distributed streamWeight openLaw g
    ring
  rw [hs,ht]
  exact (active_push B d).test g

theorem fixed_weight : Weight (fixedLaw σ τ B v) := by
  have hw := show_weight σ τ B d
  exact ⟨fun _ => hw.nn _,hw.sum.comp_injective
    (show Function.Injective (pack v) from fun r r' h =>
      congrArg Prod.snd ((splitColors n d).injective (a₁ := (v,r)) (a₂ := (v,r')) h))⟩

variable {P : Finset (Site n) → ℝ}

theorem fixed_dressed_wind (hh : Polar.Prize P) (b : ℝ) :
    P B * (∑' z, dressed σ τ B v (r,z)) ≤
      2 * ∑' z, dressed σ τ B v (r,z) * bit (moved b (r,z)) := by
  have he := target_reward hh B (need σ τ v r)
    ((wind false (reading r):ℝ) + b)
    ((reduced_push 0).weight (reduced_weight 0))
  exact reward_scale (mul_nonneg (remaining_nn B r)
    (mul_nonneg (tray_nn v) (frozen_nn σ τ B v r))) he

end QXY.Mark
