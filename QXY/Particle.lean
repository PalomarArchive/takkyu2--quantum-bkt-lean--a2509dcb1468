module

public import QXY.Variance
import Mathlib.Tactic.Positivity

/-! Nonzero terms in the full trace. The one-particle states only witness positivity. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix

namespace QXY

variable {m n : ℕ} {J β : ℝ}

def particle (m : ℕ) (x : Site n) : State m n :=
  fun y => if y = x then ⟨1, by omega⟩ else 0

theorem create_pos (m : ℕ) (x : Site n) : 0 < raise m x (particle m x) 0 := by
  have h : ((particle m x) x).val = ((0 : State m n) x).val + 1 ∧
      ∀ y, y ≠ x → particle m x y = (0 : State m n) y :=
    ⟨by simp [particle], fun y hy => by simp [particle, hy]⟩
  rw [raise, Matrix.of_apply, ite_eq_left h]
  simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, zero_add, sub_zero, one_mul]
  positivity

theorem move_pos (m : ℕ) (x y : Site n) : 0 < pair m x y (particle m x) (particle m y) :=
  (mul_pos (create_pos m x) (create_pos m y)).trans_le
    ((raise_nn m x).part (raise_nn m y).transpose (particle m x) (particle m y) 0)

def along (x : Site n) (i : Bool) (k : ℕ) : Site n :=
  x + if i then (0, (k : Coord n)) else ((k : Coord n), 0)

@[simp] theorem along_zero (x : Site n) (i : Bool) : along x i 0 = x := by
  cases i <;> ext <;> simp [along]

theorem along_succ (x : Site n) (i : Bool) (k : ℕ) :
    along x i (k + 1) = along x i k + step i := by
  cases i <;> ext <;> simp [along, step, add_assoc]

theorem along_coord (i : Bool) (k : ℕ) :
    coord i (along (0 : Site n) i k) = k := by
  cases i <;> simp [coord, along]

theorem along_full (x : Site n) (i : Bool) : along x i (side n) = x := by
  cases i <;> ext <;> simp [along]

def route (x : Site n) (i : Bool) : ℕ → List (Arc n)
  | 0 => []
  | k + 1 => ((along x i k, i), false) :: route x i k

theorem along_pos (m : ℕ) (x : Site n) (i : Bool) (k : ℕ) :
    0 < chain m (route x i k) (particle m (along x i k)) (particle m x) := by
  induction k with
  | zero => rw [route, chain_nil, along_zero, Matrix.one_apply_eq]; exact zero_lt_one
  | succ k h =>
    rw [route, chain_cons, along_succ]
    refine lt_of_lt_of_le ?_ ((hop_nn _ _).part (chain_nn _ _) _ _ (particle m (along x i k)))
    exact mul_pos (move_pos m _ _) h

theorem route_cross (i : Bool) (k : ℕ) (hk : k < side n) :
    cross i (((along (0 : Site n) i k), i), false) =
      if k + 1 = side n then 1 else 0 := by
  simp only [cross, along_coord, ZMod.val_natCast_of_lt hk, true_and, Bool.false_eq_true,
    ite_false]

theorem route_short (i : Bool) (k : ℕ) (hk : k < side n) :
    wind i (route (0 : Site n) i k) = 0 := by
  induction k with
  | zero => simp [wind, route]
  | succ k h =>
    rw [route]
    change cross i (⟨(along (0 : Site n) i k, i), false⟩) + wind i (route (0 : Site n) i k) = _
    rw [route_cross _ _ (by omega), ite_eq_right (by omega), h (by omega), add_zero]

theorem route_wind (i : Bool) (n : ℕ) :
    wind i (route (0 : Site n) i (side n)) = 1 := by
  change wind i (route (0 : Site n) i ((n + 3) + 1)) = 1
  rw [route]
  change cross i (⟨(along (0 : Site n) i (n + 3), i), false⟩) +
    wind i (route (0 : Site n) i (n + 3)) = _
  rw [route_cross _ _ (by unfold side; omega), ite_eq_left rfl,
    route_short _ _ (by unfold side; omega), add_zero]

theorem entry_trace_pos {I : Type} [Fintype I] {A : Matrix I I ℝ} (h : PositiveEntries A)
    (i : I) (hi : 0 < A i i) : 0 < A.trace :=
  hi.trans_le (single_le_sum (f := fun j => A j j) (fun j _ => h j j) (mem_univ i))

theorem D_pos (hJ : 0 < J) (hβ : 0 < β) (m n : ℕ) (i : Bool) : 0 < D m n J β i := by
  apply D_pos_of_wind hJ hβ m i _ (route_wind i n)
  apply entry_trace_pos (chain_nn _ _) (particle m 0)
  simpa only [along_full] using along_pos m (0 : Site n) i (side n)

theorem U_pos (hJ : 0 < J) (hβ : 0 < β) (m n : ℕ) (i : Bool) : 0 < U m n J β i :=
  (D_pos hJ hβ m n i).trans_le (D_le_U hJ.le hβ.le m n i)

theorem walk_pos (m : ℕ) (x : Site n) :
    ∃ u : List (Arc n), 0 < chain m u (particle m x) (particle m 0) := by
  let y := along (0 : Site n) false x.1.val
  have he : along y true x.2.val = x := by
    ext <;> simp [y, along]
  refine ⟨route y true x.2.val ++ route 0 false x.1.val, ?_⟩
  rw [chain_append]
  have h := along_pos m y true x.2.val
  rw [he] at h
  exact (mul_pos h (along_pos m (0 : Site n) false x.1.val)).trans_le
    ((chain_nn m _).part (chain_nn m _) _ _ (particle m y))

theorem G_pos (hJ : 0 < J) (hβ : 0 < β) (m : ℕ) (x : Site n) : 0 < G m J β x := by
  obtain ⟨u, hu⟩ := walk_pos m x
  have ht : 0 < (chain m u * pair m 0 x).trace :=
    entry_trace_pos ((chain_nn m u).mul (pair_nn m 0 x)) (particle m x)
      ((mul_pos hu (move_pos m 0 x)).trans_le
        ((chain_nn m u).part (pair_nn m 0 x) _ _ (particle m 0)))
  apply div_pos _ (Z_pos hJ.le hβ.le _ _)
  rw [heat_eq]
  refine lt_of_lt_of_le ?_ (wt_le_trace (fun _ => (mul_pos hβ hJ).le) (pair_nn _ _ _) u)
  rw [wt, factor_const]
  positivity

end QXY
