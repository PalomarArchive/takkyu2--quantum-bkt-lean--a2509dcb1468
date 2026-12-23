module

public import QXY.OneBond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Volume-independent short-distance floors. -/

@[expose] public section
noncomputable section

open Classical Matrix

namespace QXY

variable {m n : ℕ} {c : ℝ}

def edgeFloor (m : ℕ) (c : ℝ) :=
  c / (Real.exp (16*c*cap m^2) * ((m:ℝ)+2)^2)

theorem edgeFloor_pos (hc : 0 < c) (m : ℕ) : 0 < edgeFloor m c := by
  unfold edgeFloor
  positivity

theorem reverse_entry (m : ℕ) (a : Arc n) :
    EntryLE (hop m (rev a)) (sx m (src a) * sx m (dst a)) := by
  rw [hop,pair,src_rev,dst_rev]
  apply EntryLE.mul _ _ (sx_nn m _) (raise_nn m _).transpose
  · exact fun i j => le_add_of_nonneg_right ((raise_nn m _).transpose i j)
  · exact fun i j => le_add_of_nonneg_left (raise_nn m _ i j)

theorem edge_insert (hc : 0 ≤ c) (m : ℕ) (a : Arc n) :
    c * (rest m (ends a) c).trace ≤
      (evol m n c * (sx m (src a) * sx m (dst a))).trace * ((m:ℝ)+2)^2 := by
  have h := insert_hop hc m (P := ends a) (a := a) (by simp [ends]) (by simp [ends])
  have he := (h.mul (reverse_entry m a) (evol_nn hc m n) (hop_nn m _)).trace
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,trace_smul,smul_eq_mul] at he
  refine (mul_le_mul_of_nonneg_left (rest_pair_floor hc m a) hc).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem nearest_floor (hc : 0 ≤ c) (m : ℕ) (a : Arc n) :
    edgeFloor m c ≤ equalCorr m c (src a) (dst a) := by
  have h := rest_cost hc m (ends a)
  rw [ends_card,Nat.cast_ofNat,show (8:ℝ)*2 = 16 by norm_num] at h
  have he := edge_insert hc m a
  rw [← equal_part] at he
  rw [edgeFloor,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (part_pos m n c)
  linarith only [mul_le_mul_of_nonneg_left h hc,
    mul_le_mul_of_nonneg_left he (Real.exp_pos (16*c*cap m^2)).le]

def localFloor (m : ℕ) (c : ℝ) :=
  min (1 / Real.exp (8*c*cap m^2)) (min (edgeFloor m c) (edgeFloor m c ^ 2 / (4*cap m^2)))

theorem localFloor_pos (hc : 0 < c) (m : ℕ) : 0 < localFloor m c := by
  have := edgeFloor_pos hc m
  have := cap_pos m
  unfold localFloor
  positivity

theorem onsite_floor (hc : 0 ≤ c) (m : ℕ) (x : Site n) :
    localFloor m c ≤ equalCorr m c x x := by
  have h := diagonal_time hc le_rfl m x
  rw [add_zero] at h
  exact (min_le_left ..).trans ((div_le_iff₀ (Real.exp_pos _)).mpr
    (by rw [mul_comm]; exact h))

theorem step_floor (hc : 0 ≤ c) (m : ℕ) (x : Site n) (i : Bool) :
    edgeFloor m c ≤ equalCorr m c x (x + step i) :=
  nearest_floor hc m ((x,i),false)

theorem short_floor (hc : 0 < c) (m : ℕ) (x : Site n) (i : Bool) (a : ℕ) (ha : a ≤ 2) :
    localFloor m c ≤ equalCorr m c x (x + a • step i) := by
  rcases show a = 0 ∨ a = 1 ∨ a = 2 by omega with rfl|rfl|rfl
  · simpa using onsite_floor hc.le m x
  · rw [one_smul]
    exact (min_le_of_right_le (min_le_of_left_le (step_floor hc.le m x i)))
  rw [two_smul,← add_assoc]
  refine min_le_of_right_le (min_le_of_right_le ?_)
  rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos (cap_pos _) _)),mul_comm _ (4*_),sq]
  have h := step_floor hc.le m x i
  exact (mul_le_mul h (step_floor hc.le m (x+step i) i) (edgeFloor_pos hc m).le
    (equal_nn hc.le m _ _)).trans (join_equal hc.le m _ _ _)

end QXY
