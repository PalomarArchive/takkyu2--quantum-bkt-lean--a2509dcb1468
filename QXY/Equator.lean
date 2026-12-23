module

public import QXY.Interior
public import QXY.Corridor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform amplitude control in an equatorial strip, including both integer and half-integer spins. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {m n d : ℕ} {v w : ℝ} {s : Script n d} {x : Site n}

def Hill (m : ℕ) := 100000000000 ≤ cap m
def mild (m : ℕ) (v : ℝ) := |v-spin m| ≤ cap m/32000
def epsilon : ℝ := 1/100000000000
def basis (m : ℕ) (v : ℝ) := max (9/10) (amp m v - 4/1000000000000)

theorem basis_floor (m : ℕ) (v : ℝ) : 9/10 ≤ basis m v := le_max_left ..
theorem basis_nn (m : ℕ) (v : ℝ) : 0 ≤ basis m v := le_trans (by norm_num) (basis_floor ..)
theorem basis_le (m : ℕ) (v : ℝ) : basis m v ≤ 1 :=
  max_le (by norm_num) (by linarith [amp_le m v])

theorem close_position (hs : Straight 1024 x s) (hd : |delta x s| ≤ 792)
    (a : Arc n) (i : Fin (s a).1) (v : ℝ) :
    |v + before x s (toEvent s ⟨a,i⟩) + bit (x = src a) - v| ≤ 9000 := by
  let u := toEvent s ⟨a,i⟩
  have ht : 0 ≤ u.time := stamp_nn ..
  have hu : u.time < 1 := stamp_lt ..
  have hl : |delta x s * u.time| ≤ 792 := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu.le).trans hd
  have hh := near_line hs ht hu
  change |v + before x s u + bit (x = src a) - v| ≤ _
  push_cast at hh
  rw [abs_le] at hh hl ⊢
  constructor <;> linarith [bit_le (x = src a),bit_nn (x = src a)]

theorem strip_amp (h : |w-cap m| ≤ cap m/30000) : 91/100 ≤ amp m w := by
  have hp := cap_pos m
  apply le_of_mul_le_mul_right _ hp
  apply le_of_sq_le_sq _ (mul_nonneg (amp_nn ..) hp.le)
  rw [amp_sq (h.trans (by linarith))]
  exact by nlinarith [sq_le_sq.mpr (h.trans (le_abs_self _))]

theorem change_amp (hm : Hill m) (hv : |v-cap m| ≤ cap m/30000)
    (hw : |w-cap m| ≤ cap m/30000) (h : |w-v| ≤ 9000) :
    |amp m w-amp m v| ≤ 4/1000000000000 := by
  have hc := cap_pos m
  have hh : |(w-cap m)+(v-cap m)| ≤ 2*cap m/30000 :=
    (abs_add_le ..).trans (by linarith)
  have hg : |amp m w-amp m v| * ((amp m w+amp m v)*cap m^2) ≤ 9000*(2*cap m/30000) := by
    have he : (amp m w-amp m v)*((amp m w+amp m v)*cap m^2) =
        (v-w)*((w-cap m)+(v-cap m)) := by
      nlinarith only [amp_sq (hw.trans (by linarith)),amp_sq (hv.trans (by linarith))]
    have ha := mul_nonneg (add_nonneg (amp_nn m w) (amp_nn m v)) (sq_nonneg (cap m))
    rw [← abs_of_nonneg ha,← abs_mul,he,abs_mul,abs_sub_comm]
    exact mul_le_mul h hh (abs_nonneg _) (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < 18/10*(cap m)^2 by positivity)
  calc
    _ ≤ |amp m w-amp m v| * ((amp m w+amp m v)*cap m^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith [strip_amp hw,strip_amp hv]) (sq_nonneg _)) (abs_nonneg _)
    _ ≤ _ := hg.trans (by unfold Hill at hm; nlinarith)

theorem basis_bounds (hm : Hill m) (hv : mild m v) (h : |w-v| ≤ 9000) :
    basis m v ≤ amp m w ∧ (1-epsilon)*amp m w ≤ basis m v := by
  have h₁ : |v-cap m| ≤ cap m/31000 := by
    unfold mild at hv
    rw [abs_le] at hv ⊢
    unfold Hill at hm
    constructor <;> linarith [show cap m = spin m+1/2 by rfl]
  have h₂ : |w-cap m| ≤ cap m/30000 :=
    (abs_sub_le w v (cap m)).trans (by unfold Hill at hm; linarith)
  have hh := change_amp hm (h₁.trans (by linarith [cap_pos m])) h₂ h
  obtain ⟨hh₁,hh₂⟩ := abs_le.mp hh
  have ha := strip_amp h₂
  unfold basis epsilon
  exact ⟨max_le (by linarith) (by linarith),le_max_of_le_right (by linarith)⟩

end QXY.Rough
