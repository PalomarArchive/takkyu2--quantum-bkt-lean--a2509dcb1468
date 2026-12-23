module

public import QXY.ReturnChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single rate and a single probability bound for all magnetic cells. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}
variable {panel : Panel} {b₀ j₀ n₀ l₀ : ℕ}
namespace Book
variable {B₀ : Book} (R₀ : Book)


def tax : ℝ := 299/10
def gain := log (139/100)
def floorZ := (393/2)*R₀.panel.lower^2
def lowReading := 18981/20000 * R₀.floorZ - 11/10 - log (Polar.p R₀.floorZ)
def fee (b : ℕ) := exp (gain*b+R₀.lowReading-tax)

def taxOK (c : ℕ) : Bool :=
  let z := (⟨393,2⟩:RQ)*R₀.panel.low.sqr
  let y := (RQ.nat 31 - (⟨18981,20000⟩:RQ)*z).powerExp 2048
  (y*(RQ.nat 1+(⟨3,5⟩:RQ)*z)).below (RQ.nat c)

def lossOK (c b : ℕ) : Bool :=
  decide ((unitPrice-R₀.net b 0)*c*100^b ≤ unitPrice*139^b)

structure TariffOK (R₀ : Book) (c : ℕ) : Prop where
  certified : R₀.taxOK c = true
  full : c*100^(R₀.short+1) ≤ 139^(R₀.short+1)
  loss : ∀ b ≤ R₀.short, R₀.lossOK c b = true

theorem gain_pos : 0 < gain := log_pos (by norm_num)
theorem floor_pos : 0 ≤ R₀.floorZ := by unfold floorZ; positivity

theorem tariff_ceiling (hc : R₀.TariffOK N) : exp (tax-R₀.lowReading) ≤ N := by
  have hp : 0 < Polar.p R₀.floorZ := by have := R₀.floor_pos; unfold Polar.p; positivity
  have he : exp (tax-R₀.lowReading) = exp (31-18981/20000 * R₀.floorZ)*Polar.p R₀.floorZ := by
    rw [lowReading,tax,show (299/10:ℝ)-(18981/20000*R₀.floorZ-11/10-log (Polar.p R₀.floorZ)) =
      31-18981/20000*R₀.floorZ+log (Polar.p R₀.floorZ) by ring,exp_add,exp_log hp]
  have h₁ : RQ.Is ⟨393,2⟩ (393/2) := fun _ => by norm_num [RQ.value]
  have h₂ : RQ.Is ⟨18981,20000⟩ (18981/20000) := fun _ => by norm_num [RQ.value]
  have h₃ : RQ.Is ⟨3,5⟩ (3/5) := fun _ => by norm_num [RQ.value]
  have h₄ : (RQ.nat 31).Is 31 := by simpa using RQ.whole 31
  have hz := h₁.mul R₀.panel.lowQ.sqr
  rw [he]
  exact (((h₄.sub (h₂.mul hz)).above.powerExp 2048).mul
    (RQ.one.add (h₃.mul hz)).above).le (RQ.whole N) hc.certified

theorem fee_eq (b : ℕ) :
    R₀.fee b = ((139:ℝ)^b/100^b)/exp (tax-R₀.lowReading) := by
  rw [fee,show gain*b+R₀.lowReading-tax=b*gain-(tax-R₀.lowReading) by ring,
    exp_sub,exp_nat_mul,gain,exp_log (by norm_num),div_pow]

theorem fee_step (hb : b₀ ≤ j₀) : R₀.fee b₀ ≤ R₀.fee j₀ := by
  rw [fee,fee,exp_le_exp,sub_le_sub_iff_right,add_le_add_iff_right]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) gain_pos.le

theorem fee_full (hc : R₀.TariffOK N) (hb : R₀.short < b₀) : 1 ≤ R₀.fee b₀ := by
  apply le_trans _ (R₀.fee_step hb)
  rw [fee_eq,one_le_div (exp_pos _)]
  refine (R₀.tariff_ceiling hc).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  exact_mod_cast hc.full

end Book

end QXY.Cascade
