module

public import QXY.WidthTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A downward-rounded probability grid. Its entries need only satisfy local inequalities. -/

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

def unitPrice : ℕ := 10^20
def money (j : ℕ) := j/(unitPrice:ℝ)

theorem price_pos : 0 < (unitPrice:ℝ) := by unfold unitPrice; positivity
theorem money_nn (k : ℕ) : 0 ≤ money k := div_nonneg (Nat.cast_nonneg _) price_pos.le
theorem money_le {j k : ℕ} (h : j ≤ k) : money j ≤ money k :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) price_pos.le
theorem cash_one : money unitPrice = 1 := div_self price_pos.ne'
theorem cash_zero : money 0 = 0 := by simp [money]

def priceAt (s : List ℕ) (b j : ℕ) := item 68 (readRow s b) j

structure Book where
  panel : Panel
  depth : ℕ
  forward : List ℕ
  erased : List ℕ
  returns : List ℕ
  short : ℕ
  long : ℕ

namespace Book

variable (R₀ : Book)

def safe (b j : ℕ) := b+j ≤ R₀.panel.span ∧ j ≤ R₀.panel.top (b+j)

instance (b j : ℕ) : Decidable (R₀.safe b j) := by unfold safe; infer_instance

def credit (b j : ℕ) :=
  if R₀.safe b j then priceAt R₀.forward b j else 0

def play (b j : ℕ) :=
  if R₀.safe b j ∧ R₀.safe b (j+1) then R₀.credit (b+1) j else 0

def forwardOK (b j : ℕ) : Bool :=
  let k := R₀.panel.span-b
  R₀.play b j ≤ R₀.play b (j-1) &&
    k*R₀.credit b j ≤ (k-j)*R₀.play b j+j*R₀.play b (j-1)

def bookOK (b : ℕ) : Bool :=
  R₀.credit b 0 ≤ unitPrice &&
    (decide (b = R₀.panel.span) || scan (R₀.forwardOK b) (R₀.panel.span-b+1))

def Forward := ∀ b ≤ R₀.panel.span, R₀.bookOK b = true

theorem rule (hc : R₀.Forward) (hb : b₀ < R₀.panel.span)
    (hj : b₀+j₀ ≤ R₀.panel.span) :
    let k := R₀.panel.span-b₀
    R₀.play b₀ j₀ ≤ R₀.play b₀ (j₀-1) ∧
      k*R₀.credit b₀ j₀ ≤ (k-j₀)*R₀.play b₀ j₀+j₀*R₀.play b₀ (j₀-1) := by
  have ht := hc _ hb.le
  simp only [bookOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  have he := scan_spec (ht.2.resolve_left hb.ne) (m:=j₀) (by omega)
  simpa only [forwardOK,Bool.and_eq_true,decide_eq_true_eq] using he

theorem forward_bound (hc : R₀.Forward) (hb : b₀ < R₀.panel.span)
    (hj : b₀+j₀ ≤ R₀.panel.span) :
    ((R₀.panel.span-b₀:ℕ):ℝ)*money (R₀.credit b₀ j₀) ≤
      rollStep (fun j => money (R₀.play b₀ j)) (R₀.panel.span-b₀) j₀ := by
  have he := (R₀.rule hc hb hj).2
  have hg := (Nat.cast_le (α:=ℝ)).mpr he
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : j₀ ≤ R₀.panel.span-b₀)] at hg
  rw [rollStep,money,money,money,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hg price_pos.le

end Book

end QXY.Cascade
