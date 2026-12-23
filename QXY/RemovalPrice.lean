module

public import QXY.RemovalGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the same weights for every length up to the largest checked length. -/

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


theorem outside (k : ℕ) (hj : R₀.depth < j₀) : R₀.retained k j₀ = 0 := by
  rw [retained,layer,ite_eq_right hj.not_ge,cash_zero]

theorem ends (k : ℕ) : EndsAt R₀.depth (R₀.retained k) :=
  fun _ => ⟨money_nn _,R₀.outside k⟩

theorem cost_pos (hk : 0 < k₀) : 0 < R₀.cost k₀ := by unfold cost; positivity

theorem pays_for_drop (ht : Chronology F S t e) (hp : R₀.panel.Pass)
    (hb : R₀.AtLevel F) (he : R₀.edge S.card < 1) :
    59/100 * ∑ i ∈ S, F.weight (S.erase i) ≤ R₀.cost S.card * F.weight S := by
  have hz : |R₀.edge S.card| < 1 := by rw [abs_of_nonneg (R₀.edge_nn hp _)]; exact he
  have hw : |F.c| + F.h*S.card ≤ R₀.edge S.card :=
    add_le_add (hb.abs hp) (mul_le_mul_of_nonneg_right hb.mesh (Nat.cast_nonneg _))
  have hK : 0 ≤ R₀.cost S.card := by unfold cost; positivity
  have hh : (59/100*(S.card:ℝ))^2 ≤ R₀.cost S.card ^2*(1-R₀.edge S.card^2) := by
    rw [← amp_square hz,← mul_pow,cost,div_mul_cancel₀ _ (exp_pos _).ne']
  simpa only [sub_sub_cancel] using ht.remove (k:=(S.card:ℝ)-R₀.cost S.card) hw he
    (sub_le_self _ hK) (by norm_num : (0:ℝ) ≤ 59/100) (by rwa [sub_sub_cancel])

theorem reduced (hp : R₀.panel.Pass) (hc : R₀.Deletion) (hd : R₀.Easy)
    (hk : R₀.panel.span ≤ k₀) (hl : k₀ ≤ n₀) (hn : n₀ ≤ R₀.long) (j : ℕ) :
    R₀.retained n₀ j ≤ R₀.retained k₀ j := by
  by_cases hj : j ≤ R₀.depth
  case neg => rw [R₀.outside _ (lt_of_not_ge hj),R₀.outside _ (lt_of_not_ge hj)]
  induction n₀, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    exact (R₀.debit_step hp hc hd.1 (by omega : R₀.panel.span < n+1) hn hj).1.trans
      (ih (by omega))

def harvestGrid (hp : R₀.panel.Pass) (hc : R₀.Deletion)
    (hd : R₀.Easy) (hf : R₀.Forward) : HarvestPlan R₀.panel.span R₀.depth R₀.long where
  roll := R₀.plan hf
  upper := R₀.retained
  allowance := R₀.cost
  base j := by
    apply money_le
    by_cases hj : j ≤ R₀.depth
    · exact hc.low _ hj
    rw [layer,ite_eq_right hj]
    exact Nat.zero_le _
  final _ hk hl := R₀.reduced hp hc hd hk hl le_rfl
  step _ hk hl _ hj := (R₀.debit_step hp hc hd.1 hk hl hj).2
  bound _ _ _ := R₀.ends _
  pos _ hk _ := R₀.cost_pos (Nat.zero_lt_of_lt hk)
  fit := hc.stop
  valid j hj := by
    have he : ¬R₀.safe 0 j := by
      intro ht
      exact hj.not_ge (ht.2.trans (hc.endCut _ ht.1))
    change money (R₀.credit 0 j) = 0
    rw [(R₀.stopped _ _ he).1,cash_zero]

def payout (F : Mark.Field I) := harvest (59/100) F.weight (R₀.retained R₀.long)

theorem cover (hp : R₀.panel.Pass) (hv : R₀.panel.Checked)
    (hc : R₀.Deletion) (hd : R₀.Easy) (hf : R₀.Forward)
    (ht : Chronology F S t e) (hb : R₀.AtLevel F) (hs : S.card ≤ R₀.long) :
    R₀.payout F S ≤ F.weight S := by
  apply (R₀.harvestGrid hp hc hd hf).upper_bound _ hs
  refine ⟨by norm_num,fun _ => prod_nonneg fun _ _ => sqrt_nonneg _,
    R₀.faces hp hv ht hb hf,fun _ => R₀.small hp hv ht hb hd,?_⟩
  intro A ha _ he
  exact R₀.pays_for_drop (ht.sub ha) hp hb ((R₀.edge_mono he).trans_lt hc.valid)

end Book

end QXY.Cascade
