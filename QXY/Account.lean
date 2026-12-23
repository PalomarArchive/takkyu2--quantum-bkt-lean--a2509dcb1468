module

public import QXY.BinomialIncome
public import QXY.CutoffNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical weights after selected clock deletions pay the fractions prescribed by the stopping rule. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

theorem residue_step (b j : ℕ) :
    residue (b+1) j ≤ residue b j ∧ residue (b+1) j ≤
      3/8*residue b j+(1-3/8)*residue b (j+1) := by
  have ha : debt (b+1) j = 3/2*debt b j := by rw [debt,pow_succ,debt]; ring
  have hb : debt b (j+1) = 9/5*debt b j := by rw [debt,pow_succ,debt]; ring
  have hp : 0 ≤ debt b j := by unfold debt; positivity
  have ht (k : ℕ) : 0 ≤ residue b k := le_max_left ..
  have hu (k : ℕ) : 1 - debt b k ≤ residue b k := le_max_right ..
  constructor
  · refine max_le (ht _) ?_
    linarith only [ha,hp,hu j]
  refine max_le ?_ ?_
  · linarith only [ht j,ht (j+1)]
  linarith only [ha,hb,hu j,hu (j+1)]

def account : Returns factor where
  income := residue
  blank := binomial_end
  rate _ _ := 3/8
  step b j _ := residue_step b j

variable {I : Type} {F : Mark.Field I} {S T B : Finset I} {f : Finset I → ℝ} {i : I}

def Calibrated (F : Mark.Field I) := |F.c| ≤ 19/100 ∧ F.h ≤ 1/1400

theorem three_fee : Real.exp (Mark.Field.toll (19/100+372/1400) (372/1400)) ≤ 4/3 := by
  refine Mark.Field.exp_fence (k:=32) (by decide) ?_ ?_ ?_ <;> norm_num [Mark.Field.toll]

def Box (f : Finset I → ℝ) := FaceBound f (1/2) 3 372 0 (5/6)

theorem Calibrated.box (h : Calibrated F) : Box F.weight := by
  have hh : 3/4 ≤ Real.exp (-(Mark.Field.toll (19/100+372/1400) (372/1400))) := by
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    linarith [three_fee]
  have hv : Mark.Valid (1/2) 3 (-(Mark.Field.toll (19/100+372/1400) (372/1400))) := by
    constructor <;> linarith
  exact F.guarded_cube hv (by norm_num) (by linarith [h.2]) (by linarith [h.1])
    (by linarith) (by linarith [three_fee])

theorem Box.easy (h : Box f) (hs : S.card ≤ 122) : 0 ≤ Zp (1/2) f S :=
  (FaceBound.cap h (by norm_num) (by norm_num)
    (by linarith [show (S.card:ℝ) ≤ 122 by exact_mod_cast hs] : (S.card:ℝ)*3 ≤ 372)).1.le

theorem Box.earned (h : Box f) (S : Finset I) : account.Valid 122 (1/2) f S := by
  refine ⟨factor_bound,by norm_num,fun _ _ => h.easy,fun j hj => ?_,?_⟩
  · exact le_antisymm ((binomial_end j).trans ((factor_bound j).2 hj).le) (le_max_left ..)
  intro T B i hi hd _ he
  have hh : 3*T.card+B.card ≤ 368 := by
    by_contra! hz
    exact he (max_eq_left (sub_nonpos.mpr (debt_high (by omega))))
  have ha : ((T.card:ℝ)+1)*3+B.card ≤ 372 := by
    have hb : 3*(T.card:ℝ)+B.card ≤ 368 := by exact_mod_cast hh
    linarith
  have h₁ := disjoint_insert_right.mp hd
  have h₂ : Disjoint (insert i T) B := disjoint_insert_left.mpr ⟨hi,h₁.2⟩
  have hp := (FaceBound.pos h hd (by rw [card_insert_of_notMem hi]; push_cast; linarith)).le
  have hq := (FaceBound.pos h h₂ (by rw [card_insert_of_notMem h₁.1]; push_cast; exact ha)).le
  refine ⟨hp,hq,?_⟩
  change 3/8*face _ f T (insert i B) ≤ _
  rw [face_step _ _ _ h₁.1]
  linarith only [(FaceBound.ratio h h₂ h₁.1 ha).2]

end QXY.Polar
