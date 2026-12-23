module

public import QXY.DirectedSlab
public import QXY.JoinedTime
public import QXY.JointMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed count tilts. Only the symmetric part of the matrix perturbation costs pressure. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open Matrix NormedSpace QXY.Ray QXY.Mark
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ} {r : ℝ}

theorem tilted_end_cost (hA : A.IsSymm) (h : Bound (symmPart B) r) {t : ℝ} (ht : 0 ≤ t) :
    (exp (symmPart (t • (A+B - r • (1 : Matrix I I ℝ))))).trace ≤
      (exp (t • A)).trace := by
  have e : symmPart (t • (A+B - r • (1 : Matrix I I ℝ))) =
      t • (A+symmPart B - r • (1 : Matrix I I ℝ)) := by
    ext i j
    simp only [symmPart,transpose_smul,transpose_sub,transpose_add,hA.eq,transpose_one,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hs : (symmPart B).IsSymm := by
    rw [IsSymm,symmPart,transpose_add,transpose_smul,transpose_smul,transpose_transpose,add_comm]
  rw [e,trim,trace_smul,smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),
    smul_add,mul_comm r]
  exact pressure_cost (hA.smul _) (hs.smul _) (h.smul ht)

variable {D : Type} [Fintype D] [DecidableEq D]
  {X Y E : Matrix D D ℝ} {ρ a c : ℝ}

theorem signed_joint [Nonempty D] (ha : 0 < a) (hc : 0 ≤ c)
    (hA : X.IsSymm) (hB : Y.IsSymm) (hE : Bound (symmPart E) ρ)
    (hZ : 0 < (exp ((a+c) • X)).trace)
    (h : (exp Y * exp ((a+c) • X)).trace ≤ (exp ((a+c) • X)).trace) :
    (exp (a • (X+E)) * (exp ((c/(a+c)/2) • Y) * exp (c • X) *
      exp ((c/(a+c)/2) • Y))).trace ≤ Real.exp (ρ*a) * (exp ((a+c) • X)).trace := by
  have ht := add_pos_of_pos_of_nonneg ha hc
  have hh := share_outer hB (hA.smul _) h (c/(a+c))
  rw [smul_smul,div_mul_cancel₀ _ ht.ne'] at hh
  have hi := share_exp (tilted_end_cost hA hE ht.le) (a/(a+c))
  rw [smul_smul,div_mul_cancel₀ _ ht.ne',trim] at hi
  have hk := Share.mul hZ (div_pos ha ht) (div_nonneg hc ht.le) hi hh
  rw [← add_div,div_self ht.ne'] at hk
  have hu := hk.bound
  rwa [Matrix.smul_mul,trace_smul,smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hu

variable {n : ℕ} {g : Arc n → ℝ}

def Opposed (g : Arc n → ℝ) := ∀ v, 0 ≤ g v + g (rev v)

theorem Opposed.cost (h : Opposed g) (m : ℕ) :
    Bound (symmPart (gen m n (fun v => Real.exp (g v)-1))) (overhead g * cap m^2) := by
  let f (v : Arc n) := Real.exp (g v)-1
  have hn (v : Arc n) : 0 ≤ (1/2:ℝ)*f v + 1/2*f (rev v) := by
    unfold f
    linarith [Real.add_one_le_exp (g v),Real.add_one_le_exp (g (rev v)),h v]
  have hq : ∑ v, ((1/2:ℝ)*f v+1/2*f (rev v)) = overhead g := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_rev f,← add_mul,add_halves,one_mul]
    rfl
  rw [symmPart,gen_transpose,gen_scale,gen_scale,← gen_add,← hq]
  exact gen_bound m hn

end QXY.Polar
