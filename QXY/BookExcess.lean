module

public import QXY.BookTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend the erasure comparison through one hundred additional clocks, at a quadratic cost. -/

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


def bill (x : ℝ) := 3/250*x^2+3/50*x
def markup (k : ℕ) := exp (bill (↑(k-R₀.long:ℕ)))

def factor (d : ℕ) := (134/125:ℝ)+3/125*d

theorem markup_unit (hk : k₀ ≤ R₀.long) : R₀.markup k₀ = 1 := by
  simp [markup,bill,Nat.sub_eq_zero_of_le hk]

theorem markup_growth (d : ℕ) :
    R₀.markup (R₀.long+d)*factor d ≤ R₀.markup (R₀.long+d+1) := by
  rw [markup,markup,add_assoc R₀.long d 1,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  have he : bill (↑(d+1:ℕ)) = bill d + (factor d-1) := by
    rw [bill,bill,factor]; push_cast; ring
  rw [he,exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (factor d-1)]) (exp_pos _).le

def extraOK (d : ℕ) : Bool :=
  let k := RQ.nat (R₀.long+d+1)
  let z := R₀.panel.high+Panel.pitch*k
  let g := (⟨134,125⟩:RQ)+(⟨3,125⟩:RQ)*RQ.nat d
  z.smaller (RQ.nat 1) && (Panel.inactive*k).sqr.below (((k-RQ.nat R₀.depth)*g).sqr*z.rad)

def Extension := scan R₀.extraOK 100 = true

theorem extra_cost (hp : R₀.Certified) (he : R₀.Extension) (hd : k₀ < 100) :
    let k := R₀.long+k₀+1
    R₀.edge k < 1 ∧ R₀.cost k ≤ ((k:ℝ)-R₀.depth)*factor k₀ := by
  let k := R₀.long+k₀+1
  have ht := scan_spec (p:=R₀.extraOK) he hd
  simp only [extraOK,Bool.and_eq_true] at ht
  have hz := R₀.panel.highQ.add (Panel.meshQ.mul (RQ.whole k))
  have hu : R₀.edge k < 1 := hz.lt RQ.one ht.1
  have hf : RQ.Is ⟨134,125⟩ (134/125) := fun _ => by norm_num [RQ.value]
  have h₁ : RQ.Is ⟨3,125⟩ (3/125) := fun _ => by norm_num [RQ.value]
  have hh := (Panel.seedQ.mul (RQ.whole k)).sqr.le
    ((((RQ.whole k).sub (RQ.whole R₀.depth)).mul
      (hf.add (h₁.mul (RQ.whole k₀)))).sqr.mul hz.rad) ht.2
  have ha : |R₀.edge k| < 1 := by rw [abs_of_nonneg (R₀.edge_nn hp.pass _)]; exact hu
  have hb := hp.index.1.trans hp.eraseRule.stop
  have h₀ : 0 ≤ (k:ℝ)-R₀.depth := sub_nonneg.mpr (by exact_mod_cast (show R₀.depth ≤ k by omega))
  have h₂ : 0 ≤ factor k₀ := by unfold factor; positivity
  refine ⟨hu,?_⟩
  rw [cost,div_le_iff₀ (exp_pos _)]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg h₀ h₂) (exp_pos _).le)
  rw [mul_pow _ (exp _),amp_square ha]
  exact hh

end Book

end QXY.Cascade
