module

public import QXY.Threshold
public import QXY.RowFloor
public import QXY.High
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The mass is finite and nonnegative. Its sign is detected by finite boxes. -/

@[expose] public section
noncomputable section

open Classical Filter Topology

namespace QXY

variable {m n k : ℕ} {J β r : ℝ} {i : Bool}

theorem even_top : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun k => by change k ≤ 2 * k; omega) tendsto_id

theorem even_size_top : Tendsto (fun k : ℕ => (side (2*k) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 4).comp even_top)

theorem boxRate_le_iff (hJ : 0 < J) (hβ : 0 < β) :
    boxRate m J β i k ≤ r ↔ alpha * Real.exp (-r * (side (2*k):ℝ)) ≤ D m (2*k) J β i := by
  have hd := D_pos hJ hβ m (2*k) i
  rw [boxRate, div_le_iff₀ (side_pos _), Real.log_le_iff_le_exp (div_pos alpha_pos hd),
    neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
    div_le_iff₀ hd, mul_comm (Real.exp _)]

theorem boxRate_lt_iff (hJ : 0 < J) (hβ : 0 < β) :
    r < boxRate m J β i k ↔ D m (2*k) J β i < alpha * Real.exp (-r * (side (2*k):ℝ)) :=
  lt_iff_lt_of_le_iff_le (boxRate_le_iff hJ hβ)

theorem boxRate_upper (hJ : 0 < J) (hβ : 0 < β) (m k : ℕ) (i : Bool) :
    boxRate m J β i k ≤ floorRate m J β := by
  rw [boxRate_le_iff hJ hβ]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le alpha_lt.le).trans (D_floor hJ hβ m _ i)

theorem bounded_rates (hJ : 0 < J) (hβ : 0 < β) (m : ℕ) (i : Bool) :
    BddAbove (Set.range (boxRate m J β i)) :=
  ⟨floorRate m J β, by rintro _ ⟨k,rfl⟩; exact boxRate_upper hJ hβ m k i⟩

theorem mass_upper (hJ : 0 < J) (hβ : 0 < β) (m : ℕ) (i : Bool) :
    mass m J β i ≤ floorRate m J β := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  exact boxRate_upper hJ hβ m k i

theorem box_le_mass (hJ : 0 < J) (hβ : 0 < β) (m k : ℕ) (i : Bool) :
    boxRate m J β i k ≤ mass m J β i :=
  le_csSup (bounded_rates hJ hβ _ _) (Set.mem_range_self k)

theorem mass_nonneg (hJ : 0 < J) (hβ : 0 < β) (m : ℕ) (i : Bool) : 0 ≤ mass m J β i := by
  apply le_of_tendsto_of_tendsto' (even_size_top.const_div_atTop (Real.log alpha))
    tendsto_const_nhds
  intro k
  refine le_trans ?_ (box_le_mass hJ hβ m k i)
  have hd := (D_range hJ.le hβ.le m (2*k) i).2
  exact div_le_div_of_nonneg_right
    (Real.log_le_log alpha_pos (le_div_self alpha_pos.le (D_pos hJ hβ m (2*k) i) hd.le))
    (side_pos _).le

theorem mass_floor (hJ : 0 < J) (hβ : 0 < β) (m k : ℕ) (i : Bool) :
    alpha * Real.exp (-mass m J β i * side (2*k)) ≤ D m (2*k) J β i :=
  (boxRate_le_iff hJ hβ).mp (box_le_mass hJ hβ m k i)

theorem lt_mass_iff (hJ : 0 < J) (hβ : 0 < β) :
    r < mass m J β i ↔ ∃ k, D m (2*k) J β i < alpha * Real.exp (-r * side (2*k)) := by
  constructor
  · intro h
    obtain ⟨_,⟨k,rfl⟩,hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) h
    exact ⟨k, (boxRate_lt_iff hJ hβ).mp hk⟩
  · rintro ⟨k,hk⟩
    exact lt_of_lt_of_le ((boxRate_lt_iff hJ hβ).mpr hk) (box_le_mass hJ hβ _ k _)

theorem mass_pos_iff (hJ : 0 < J) (hβ : 0 < β) :
    0 < mass m J β i ↔ ∃ k, D m (2*k) J β i < alpha := by
  simpa using (lt_mass_iff (m := m) (i := i) (r := 0) hJ hβ)

theorem mass_zero_iff (hJ : 0 < J) (hβ : 0 < β) :
    mass m J β i = 0 ↔ ∀ k, alpha ≤ D m (2*k) J β i := by
  have h : mass m J β i = 0 ↔ ¬0 < mass m J β i :=
    ⟨fun e => by simp [e],fun hn => le_antisymm (le_of_not_gt hn) (mass_nonneg hJ hβ m i)⟩
  rw [h, mass_pos_iff hJ hβ]
  simp

theorem mass_high (hJ : 0 < J) (hβ : 0 < β) (h : β * J * cap m ^ 2 ≤ 1/32) (i : Bool) :
    0 < mass m J β i := by
  obtain ⟨k,hk⟩ := ((high_vanish hJ.le hβ.le h i).comp even_top |>.eventually
    (gt_mem_nhds alpha_pos)).exists
  exact (mass_pos_iff hJ hβ).mpr ⟨k, lt_of_le_of_lt (D_le_U hJ.le hβ.le m (2*k) i) hk⟩

end QXY
