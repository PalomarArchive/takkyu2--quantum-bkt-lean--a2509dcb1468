module

public import QXY.RemovalPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluate the continuation inequality backwards, discarding branches that cease to be legal. -/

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


def net (b j : ℕ) :=
  if b ≤ R₀.short ∧ j ≤ R₀.depth then priceAt R₀.returns b j else 0

def income (b j : ℕ) := money (R₀.net b j)

def blue (b j : ℕ) := R₀.panel.rate (b+j+1) j

def backOK (b j : ℕ) : Bool :=
  let d := R₀.net (b+1) j
  let a := R₀.net b j
  let c := R₀.net b (j+1)
  let q := R₀.blue b j
  decide (d = 0) || (b+j+1 ≤ R₀.panel.span && j < R₀.panel.top (b+j+1) && d ≤ a &&
    q.den*d+q.num*c ≤ q.num*a+q.den*c)

structure Backward (R₀ : Book) : Prop where
  rows : ∀ b < R₀.short, scan (R₀.backOK b) (R₀.depth+1) = true
  finish : ∀ j ≤ R₀.depth, R₀.net 0 j ≤ R₀.layer R₀.long j

theorem real_gain (p : RQ) (hp : 0 < p.den) {l m n : ℕ}
    (h : p.den*l+p.num*n ≤ p.num*m+p.den*n) :
    money l ≤ p.value*money m+(1-p.value)*money n := by
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_mul,Nat.cast_add] at h'
  have hu := price_pos
  rw [money,money,money,RQ.value]
  field_simp
  linarith

theorem gains (h : R₀.Backward) (b j : ℕ) (hd : R₀.income (b+1) j ≠ 0) :
    b+j+1 ≤ R₀.panel.span ∧ j < R₀.panel.top (b+j+1) ∧
    R₀.income (b+1) j ≤ R₀.income b j ∧
    R₀.income (b+1) j ≤ (R₀.blue b j).value*R₀.income b j+
      (1-(R₀.blue b j).value)*R₀.income b (j+1) := by
  have hn : R₀.net (b+1) j ≠ 0 := fun he => hd (by rw [income,he,cash_zero])
  have ht : b+1 ≤ R₀.short ∧ j ≤ R₀.depth := by
    by_contra he; exact hn (ite_eq_right he)
  have hh := scan_spec (h.rows _ ht.1) (Nat.lt_succ_of_le ht.2)
  simp only [backOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hh.resolve_left hn
  exact ⟨h₁,h₂,money_le h₃,real_gain _ (by simp [blue,Panel.rate]) h₄⟩

theorem net_high (b : ℕ) (hj : R₀.depth < j₀) : R₀.income b j₀ = 0 := by
  rw [income,net,ite_eq_right (fun h => hj.not_ge h.2),cash_zero]

def awards (h : R₀.Backward) : Returns (R₀.retained R₀.long) where
  income := R₀.income
  blank j := by
    rcases le_or_gt j R₀.depth with hj|hj
    · exact money_le (h.finish _ hj)
    rw [R₀.net_high 0 hj,R₀.outside _ hj]
  rate b j := (R₀.blue b j).value
  step b j he := (R₀.gains h b j he).2.2

theorem payable (hp : R₀.panel.Pass) (hv : R₀.panel.Checked)
    (hd : R₀.Easy) (hc : R₀.Backward) (ht : Chronology F S t e)
    (hb : R₀.AtLevel F) : R₀.income S.card 0 * F.weight S ≤ R₀.payout F S := by
  apply (R₀.awards hc).lower (K:=R₀.depth)
  refine ⟨R₀.ends _,by norm_num,fun _ => R₀.small hp hv ht hb hd,
    fun _ => R₀.net_high 0,?_⟩
  intro T B i hi hg hs he
  obtain ⟨h₁,h₂,_⟩ := R₀.gains hc B.card T.card he
  exact (R₀.panel.ticket hp hv h₁ h₂).branch hp hb ht hs hg hi rfl rfl

end Book

end QXY.Cascade
