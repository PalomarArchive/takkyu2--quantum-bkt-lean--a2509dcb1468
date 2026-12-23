module

public import QXY.Booking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generate the stopping rule and justify all retained faces. -/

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


theorem stopped (b j : ℕ) (h : ¬R₀.safe b j) :
    R₀.credit b j = 0 ∧ R₀.play b j = 0 ∧ (j = 0 ∨ R₀.play b (j-1) = 0) := by
  refine ⟨ite_eq_right h,ite_eq_right (fun he => h he.1),?_⟩
  rcases eq_or_ne j 0 with he|he
  · exact Or.inl he
  exact Or.inr (ite_eq_right (fun hx => h (by simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero he)] using hx.2)))

def plan (hc : R₀.Forward) : RollPlan R₀.panel.span where
  valid := R₀.safe
  credit b j := money (R₀.credit b j)
  play b j := money (R₀.play b j)
  beginCost b hb := by
    have he := hc b hb
    simp only [bookOK,Bool.and_eq_true,decide_eq_true_eq] at he
    exact (money_le he.1).trans_eq cash_one
  stage b _ j _ := money_le (by rw [play]; split <;> omega)
  paid b _ j _ he := by
    by_contra h
    exact he (congrArg money (show R₀.play b j = _ by
      rw [play,(R₀.stopped _ _ h).1]; split <;> rfl))
  future _ hb _ hj := R₀.forward_bound hc hb hj
  fall _ hb _ hj := money_le (R₀.rule hc hb hj).1
  stop b _ j _ hn := by
    obtain ⟨he,hf,hg⟩ := R₀.stopped b j hn
    exact ⟨he ▸ cash_zero,hf ▸ cash_zero,hg.imp_right (fun hh => by rw [hh,cash_zero])⟩

abbrev AtLevel (F : Mark.Field I) := Belongs F R₀.panel.lower R₀.panel.upper (1/393)

theorem faces (hp : R₀.panel.Pass) (hv : R₀.panel.Checked)
    (ht : Chronology F S t e) (hb : R₀.AtLevel F) (hc : R₀.Forward) :
    (R₀.plan hc).Suitable (59/100) F.weight S :=
  fun _ _ hs hd hn => (R₀.panel.legal hp hv hn.1 hn.2).valid hp hb ht hs hd

def Easy := R₀.depth ≤ R₀.panel.span ∧ ∀ j ≤ R₀.depth, j ≤ R₀.panel.top j

theorem small (hp : R₀.panel.Pass) (hv : R₀.panel.Checked)
    (ht : Chronology F S t e) (hb : R₀.AtLevel F) (hc : R₀.Easy)
    (ha : A ⊆ S) (hk : A.card ≤ R₀.depth) : 0 ≤ Zp (59/100) F.weight A := by
  rw [← face_final]
  apply Legal.valid _ hp hb ht (by rwa [union_empty]) (disjoint_empty_right _)
  rw [card_empty,zero_add]
  exact R₀.panel.legal hp hv (hk.trans hc.1) (hc.2 _ hk)

end Book

end QXY.Cascade
