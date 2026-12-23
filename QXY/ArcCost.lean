module

public import QXY.Furnace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pressure cost depends only on the total increase of the symmetric hopping weights. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Mark

variable {m n ν : ℕ} {β z : ℝ} {w : Arc n → ℝ} {u : Site n → ℝ}

def bill (ν : ℕ) (β : ℝ) (w : Arc n → ℝ) (z : ℝ) :=
  ((∑ e, w e)+z)*(16*scale ν β)

theorem reduce_box (ν : ℕ) (u : Site n → ℝ) (G : Op m n) :
    symmPart (box ν u G) = box ν u (symmPart G) := by
  rw [box,symm_add,symm_fixed (pin_symm ..)]; rfl

theorem charge_cost (h : ν ≤ m+1) (hb : 0 < β) (hw : ∀ e, 0 ≤ w e)
    (hc : ∀ e, w e ≤ 10000*β) (hz : 0 ≤ z) (hz' : z ≤ β) (x y : Site n) :
    (exp (box ν (fun _ => β) (symmPart (charged m β w z x y)))).trace ≤
      Real.exp (bill ν β w z) * partition m n ν β := by
  have ht := charged_confined h hb hw hc hz hz' (fun _ => half_le_self hb.le) x y
  refine cost_bottom (A := bath m n ν β) (bath_metz m n ν hb.le) ht.metz (bath_symm ..) ht.symm ?_
  rw [show box ν (fun _ => β) (symmPart (charged m β w z x y)) - bath m n ν β =
      partTraffic m w univ + z • bridgeHop m x y by
        rw [reduce_charge,bath_eq,box,box]; abel]
  exact bill_charge ht.symm ht.metz ht.population hw hz _ _

theorem traffic_sum (w : Arc n → ℝ) (m : ℕ) (β : ℝ) :
    traffic m (fun _ => β) + traffic m w = traffic m (fun e => β+w e) := by
  simp [traffic,add_smul,sum_add_distrib]

theorem traffic_bill (h : ν ≤ m+1) (hb : 0 < β) (hw : ∀ e, 0 ≤ w e)
    (hc : ∀ e, w e ≤ 10000*β) :
    (exp (symmPart (box ν (fun _ => β) (traffic m (fun e => β+w e))))).trace ≤
      Real.exp (bill ν β w 0) * partition m n ν β := by
  rw [reduce_box,← traffic_sum]
  simpa only [charged,zero_smul,add_zero] using
    charge_cost h hb hw hc le_rfl hb.le (0:Site n) 0

theorem probe_bill (h : ν ≤ m+1) (hb : 0 < β) (hw : ∀ e, 0 ≤ w e)
    (hc : ∀ e, w e ≤ 10000*β) (x y : Site n) :
    (exp (box ν (fun _ => β) (traffic m (fun e => β+w e))) * move m x y).trace ≤
      Real.exp (bill ν β w β) / β * partition m n ν β := by
  have hm := trap_metz ν (fun _ => β)
    (traffic_pos m fun e => add_nonneg hb.le (hw e))
  have hk := probe hm ((move_nn m x y).smul hb.le)
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul] at hk
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm]
  refine hk.trans ((symmetric_bound _).trans ?_)
  rw [← traffic_sum,add_assoc,add_assoc,show
    pinning m ν (fun _ : Site n => β) univ +
      (traffic m (fun _ => β) + (traffic m w + β • move m x y)) =
        box ν (fun _ => β) (charged m β w β x y) from rfl,reduce_box]
  exact charge_cost h hb hw hc hb.le le_rfl x y

theorem free_upper (h : ν ≤ m+1) (hb : 0 < β) (n : ℕ) :
    partition m n ν β ≤ Real.exp ((Fintype.card (Arc n):ℝ) * β * (16*scale ν β)) *
      (exp (pinning m ν (fun _ : Site n => β) univ)).trace := by
  have ht := bath_confined h hb n
  refine cost_bottom (B := bath m n ν β) (pin_metz _ _ _ _) (bath_metz m n ν hb.le) (pin_symm ..) (bath_symm ..) ?_
  rw [bath_eq,box,add_sub_cancel_left]
  have he := bill_traffic ht.symm ht.metz ht.population (fun _ => hb.le)
  rw [← symm_traffic,symm_fixed (traffic_const ..),sum_const,card_univ,nsmul_eq_mul] at he
  exact he

end QXY.Bose
