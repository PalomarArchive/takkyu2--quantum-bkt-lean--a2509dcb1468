module

public import QXY.Population
public import QXY.AddProbe
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the pressure under a finite family of tilted arcs and one additional probe. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Mark

variable {m n ν : ℕ} {β z : ℝ} {w : Arc n → ℝ} {u : Site n → ℝ}

def bath (m n ν : ℕ) (β : ℝ) := (-β) • hamiltonian m n ν

theorem bath_eq (m n ν : ℕ) (β : ℝ) :
    bath m n ν β = box ν (fun _ => β) (traffic m (fun _ => β)) := by
  rw [bath,hamiltonian,box,pinning,traffic,← Finset.smul_sum,← Finset.smul_sum,
    smul_sub,neg_smul,neg_smul,sub_neg_eq_add]
  rfl

theorem bath_metz (m n ν : ℕ) (hb : 0 ≤ β) : Metz (bath m n ν β) := by
  rw [bath_eq]
  exact trap_metz ν _ (traffic_pos _ fun _ => hb)

theorem bath_symm (m n ν : ℕ) (β : ℝ) : (bath m n ν β).IsSymm := by
  rw [bath_eq]
  exact trap_symm ν _ (traffic_const ..)

theorem partition_pos (m n ν : ℕ) (hb : 0 ≤ β) : 0 < partition m n ν β :=
  (bath_metz m n ν hb).positive

theorem bath_confined (h : ν ≤ m+1) (hb : 0 < β) (n : ℕ) :
    Confined m ν β (fun _ : Site n => β) (traffic m (fun _ => β)) := by
  refine ⟨h,hb,fun _ => by linarith,?_⟩
  have hm := traffic_motion m hb.le (fun _ : Arc n => hb.le) (fun _ => le_rfl)
  rw [symm_fixed (traffic_const ..)] at hm
  exact hm.weaken (by linarith)

def charged (m : ℕ) (β : ℝ) (w : Arc n → ℝ) (z : ℝ) (x y : Site n) :=
  traffic m (fun _ => β) + (traffic m w + z • move m x y)

theorem charged_pos (m : ℕ) (hb : 0 ≤ β) (hw : ∀ e, 0 ≤ w e) (hz : 0 ≤ z)
    (x y : Site n) : PositiveEntries (charged m β w z x y) :=
  (traffic_pos m (fun _ => hb)).add ((traffic_pos m hw).add ((move_nn m x y).smul hz))

theorem reduce_charge (m : ℕ) (β : ℝ) (w : Arc n → ℝ) (z : ℝ) (x y : Site n) :
    symmPart (charged m β w z x y) =
      traffic m (fun _ => β) + (partTraffic m w univ + z • bridgeHop m x y) := by
  rw [charged,symm_add,symm_fixed (traffic_const ..),symm_add,symm_traffic,symm_smul]; rfl

theorem charged_confined (h : ν ≤ m+1) (hb : 0 < β) (hw : ∀ e, 0 ≤ w e)
    (hc : ∀ e, w e ≤ 10000*β) (hz : 0 ≤ z) (hz' : z ≤ β)
    (hu : ∀ x, β/2 ≤ u x) (x y : Site n) :
    Confined m ν β u (symmPart (charged m β w z x y)) := by
  have hk := traffic_motion m hb.le (fun _ : Arc n => hb.le) (fun _ => le_rfl)
  rw [symm_fixed (traffic_const ..)] at hk
  have ht := traffic_motion m (by positivity : 0 ≤ 10000*β) hw hc
  rw [symm_traffic] at ht
  rw [reduce_charge]
  exact ⟨h,hb,hu,(hk.add (ht.add (bridge_motion m x y hz))).weaken (by linarith)⟩

theorem bill_traffic {A : Op m n} {t : ℝ} (hs : A.IsSymm) (ha : Metz A) (ht : Pop A t)
    (hw : ∀ e, 0 ≤ w e) : avg A (partTraffic m w univ) ≤ (∑ e, w e)*t := by
  rw [partTraffic,map_sum,Finset.sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [map_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (bridge_off hs ha ht _ _) (hw e)

theorem bill_charge {A : Op m n} {t : ℝ} (hs : A.IsSymm) (ha : Metz A) (ht : Pop A t)
    (hw : ∀ e, 0 ≤ w e) (hz : 0 ≤ z) (x y : Site n) :
    avg A (partTraffic m w univ + z • bridgeHop m x y) ≤ ((∑ e, w e)+z)*t := by
  rw [map_add,map_smul,smul_eq_mul,add_mul]
  exact add_le_add (bill_traffic hs ha ht hw)
    (mul_le_mul_of_nonneg_left (bridge_off hs ha ht x y) hz)

end QXY.Bose
