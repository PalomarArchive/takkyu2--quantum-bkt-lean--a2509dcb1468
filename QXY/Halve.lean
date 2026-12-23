module

public import QXY.OneWell
public import QXY.Gibbs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove all hops touching one site, then halve just its pinning coefficient. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace

variable {m n ν : ℕ} {b : ℝ} {A R F : Op m n} {x : Site n}

theorem well_symm (m ν : ℕ) (x : Site n) : (well m ν x).IsSymm := well_t ..

theorem well_nn (m ν : ℕ) (x : Site n) : PositiveEntries (well m ν x) := by
  intro σ τ
  rw [well,diagonal_apply]
  split
  · exact sq_nonneg _
  exact le_rfl

theorem add_well_metz (ha : Metz A) (x : Site n) (ν : ℕ) (r : ℝ) :
    Metz (A+r • well m ν x) := by
  intro σ τ h
  simpa only [Matrix.add_apply,Matrix.smul_apply,well,diagonal_apply_ne _ h,smul_zero,add_zero]
    using ha σ τ h

theorem one_ratio (h : ν ≤ m+1) (hb : 0 ≤ b) (x : Site n) :
    (exp ((-(b/2)) • well m ν x)).trace ≤ 4 * (exp ((-b) • well m ν x)).trace := by
  rw [well_price,well_price,prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ x),
    prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ x) ( fun y : Site n =>
      if y = x then scalarZ m ν b else (m+2:ℝ)),ite_eq_left rfl,ite_eq_left rfl,← mul_assoc]
  have he (a : ℝ) : (∏ y ∈ univ \ {x}, if y = x then scalarZ m ν a else (m+2:ℝ)) =
      ∏ _y ∈ univ \ {x}, (m+2:ℝ) :=
    prod_congr rfl fun y hy => ite_eq_right (by simpa using (mem_sdiff.mp hy).2)
  rw [he,he]
  exact mul_le_mul_of_nonneg_right (scalarZ_ratio h hb) (prod_nonneg fun _ _ => by positivity)

theorem half_trace (h : ν ≤ m+1) (hb : 0 ≤ b)
    (hf : F ∈ supportSpace (· ≠ x) (Digit m) ℝ) (hg : Metz F) :
    (exp (F + (-(b/2)) • well m ν x)).trace ≤
      4 * (exp (F + (-b) • well m ν x)).trace := by
  have he (a : ℝ) :
      (exp (F + (-a) • well m ν x)).trace * (Fintype.card (State m n) : ℝ) =
        (exp F).trace * (exp ((-a) • well m ν x)).trace :=
    split_trace (Q := (· = x)) (by simp [Classical.em]) hf
      (Submodule.smul_mem _ _ (well_supported m ν rfl))
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card (State m n):ℝ) by positivity)
  rw [he,mul_assoc,he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (one_ratio h hb x) hg.positive.le

theorem half_local (h : ν ≤ m+1) (hb : 0 ≤ b)
    (ha : Metz A) (hs : A.IsSymm) (hr : PositiveEntries R)
    (hf : F ∈ supportSpace (· ≠ x) (Digit m) ℝ) (hg : Metz F) (ht : F.IsSymm)
    (he : A = F + (-b) • well m ν x + R) :
    b/2 * avg A (well m ν x) ≤ 3 + avg A R := by
  have hm : (exp (F + (-b) • well m ν x)).trace ≤ (exp A).trace :=
    metz_mono (add_well_metz hg x ν _) ha (ht.add ((well_symm ..).smul _)) hs
      (by rw [he,add_sub_cancel_left]; exact hr)
  have hk : 4 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have hu := cost_top ha (add_well_metz hg x ν (-(b/2))) hs (ht.add ((well_symm ..).smul _))
    ((half_trace h hb hf hg).trans (mul_le_mul hk hm (add_well_metz hg x ν _).positive.le
      (Real.exp_pos _).le))
  rw [show F + -(b/2) • well m ν x - A = (b/2) • well m ν x - R by rw [he]; module,
    map_sub,map_smul,smul_eq_mul] at hu
  linarith

end QXY.Bose
