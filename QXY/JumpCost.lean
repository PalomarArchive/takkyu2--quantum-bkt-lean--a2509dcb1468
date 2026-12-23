module

public import QXY.BaseShift
public import QXY.CubePositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound on the logarithmic cost with different prices for fixed and active clocks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

namespace Field

variable (F : Field I) {R : ℝ}

theorem log_jump (hd : Disjoint S B) (hi : i ∉ S) (hb : i ∉ B) {A : Finset I} (ha : A ⊆ S) :
    deltaOn F.logValue i (A ∪ B) = logAmp (F.atHop i (A ∪ B)) +
    (∑ j ∈ S, bit (j ∈ A) * (logAmp (F.atHop j (insert i (A ∪ B)))-logAmp (F.atHop j (A ∪ B)))) +
    ∑ j ∈ B, (logAmp (F.atHop j (insert i (A ∪ B)))-logAmp (F.atHop j (A ∪ B))) := by
  have hn : i ∉ A ∪ B := fun h => (mem_union.mp h).elim (mt (@ha i) hi) hb
  have he := hd.mono_left ha
  let k := fun j => logAmp (F.atHop j (insert i (A ∪ B)))-logAmp (F.atHop j (A ∪ B))
  have ha' : (∑ j ∈ S, bit (j ∈ A)*k j) = ∑ j ∈ A, k j := by
    rw [← sum_subset ha (f := fun j => bit (j ∈ A)*k j)
      (fun j _ hj => by rw [bit_false hj,zero_mul])]
    exact sum_congr rfl fun j hj => by rw [bit_true hj,one_mul]
  unfold k at ha'
  rw [ha',deltaOn,logValue,logValue,sum_insert hn,F.atHop_insert _ hn,F.zero,add_zero,
    sum_union he,sum_union he,sum_sub_distrib,sum_sub_distrib]
  ring

def toll (R z : ℝ) := (R^2/2 + z*R)*(1-R^2)⁻¹

theorem jump_cost (hy : 1 ≤ y) (hr : R < 1) (hd : Disjoint S B)
    (h : (S.card*y+B.card+1:ℝ)*F.h ≤ z) (hc : |F.c|+z ≤ R) (hi : i ∉ S) (hb : i ∉ B) :
    Expense S y (fun A => deltaOn F.logValue i (A ∪ B)) (toll R z) := by
  have h₀ : |F.c|+(S.card*y+B.card+1:ℝ)*F.h ≤ R := by linarith
  have hz := F.shifted_cost hy hd (R := R) (by linarith [F.nn]) i
  have ha := expense_sum S _ _ fun j _ =>
    (coordinate S hy j).mul (F.shifted_jump hy hr hd h₀ hi hb j)
  have he := expense_sum B _ _ fun j _ => F.shifted_jump hy hr hd h₀ hi hb j
  rw [sum_const,nsmul_eq_mul] at ha he
  refine ((((expense_log hy hr hz).add ha).add he).up (by linarith) ?_).congr
    fun A hA => (F.log_jump hd hi hb hA).symm
  have hp := hz.nn
  have hh : 0 ≤ R*(1-R^2)⁻¹ := mul_nonneg hp (inv_nonneg.mpr (by nlinarith))
  unfold toll
  linarith only [mul_le_mul_of_nonneg_right h hh, mul_nonneg F.nn hh]

end Field

end QXY.Mark
