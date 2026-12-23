module

public import QXY.Growth
public import QXY.Witness
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The zero- and two-point pressure costs with asymmetric rates, including a real gauge field. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Mark

variable {m n ν : ℕ} {β z r : ℝ} {B : Op m n} {w : Arc n → ℝ}

theorem even_traffic (m : ℕ) (w : Arc n → ℝ) :
    symmPart (traffic m w) = traffic m (evenWeight w) := by
  rw [symmPart,traffic_t,traffic,traffic,traffic,Finset.smul_sum,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [smul_smul,smul_smul,← add_smul,evenWeight]
  congr 1
  ring

structure Test (β : ℝ) (B : Op m n) (r : ℝ) : Prop where
  pos : PositiveEntries B
  nn : 0 ≤ r
  source : ∃ (x y : Site n) (z : ℝ), 0 ≤ z ∧ z ≤ β ∧ ∀ A : Op m n, Metz A →
    (exp A * B).trace ≤ r * (exp (A+z • move m x y)).trace

theorem test_one (m n : ℕ) (hb : 0 ≤ β) : Test β (1:Op m n) 1 :=
  ⟨positive_one,zero_le_one,0,0,0,le_rfl,hb,by simp⟩

theorem test_move (m : ℕ) (x y : Site n) (hb : 0 < β) : Test β (move m x y) β⁻¹ := by
  refine ⟨move_nn m x y,by positivity,x,y,β,hb.le,le_rfl,fun A ha => ?_⟩
  have hu := probe ha ((move_nn m x y).smul hb.le)
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at hu
  rwa [le_inv_mul_iff₀ hb]

def liftBox (m ν : ℕ) (β : ℝ) (w : Arc n → ℝ) :=
  box ν (fun _ => β) (traffic m w)

def rise (β : ℝ) (w : Arc n → ℝ) (e : Arc n) := evenWeight w e - β

theorem lifted_even (m ν : ℕ) (β z : ℝ) (w : Arc n → ℝ) (x y : Site n) :
    symmPart (liftBox m ν β w + z • move m x y) =
    box ν (fun _ => β) (symmPart (charged m β (rise β w) z x y)) := by
  have he : traffic m (fun _ : Arc n => β) + traffic m (rise β w) = traffic m (evenWeight w) := by
    rw [traffic_sum]
    simp only [rise,add_sub_cancel]
  rw [symm_add,liftBox,reduce_box,even_traffic,charged,← add_assoc (traffic m (fun _ : Arc n => β)),
    symm_add,he,symm_fixed (show (traffic m (evenWeight w)).IsSymm by
      rw [IsSymm,traffic_t]; simp only [even_rev ]),box,box,add_assoc]

theorem test_bill (h : ν ≤ m+1) (hb : 0 < β) (ht : Test β B r) (hw : ∀ e, 0 ≤ w e)
    (he : ∀ e, β ≤ evenWeight w e) (hu : ∀ e, evenWeight w e - β ≤ 10000*β) :
    (exp (liftBox m ν β w) * B).trace ≤
      r * (Real.exp (bill ν β (rise β w) β) * partition m n ν β) := by
  obtain ⟨x,y,z,hz,hz',hx⟩ := ht.source
  refine (hx (liftBox m ν β w) (trap_metz ν _ (traffic_pos _ hw))).trans
    (mul_le_mul_of_nonneg_left ((symmetric_bound _).trans ?_) ht.nn)
  rw [lifted_even]
  refine (charge_cost (w:=rise β w) h hb (fun e => sub_nonneg.mpr (he e)) hu hz hz' x y).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hz') (mul_nonneg (by norm_num)
      (scale_pos ν β).le))) (partition_pos m n ν hb.le).le

end QXY.Bose
