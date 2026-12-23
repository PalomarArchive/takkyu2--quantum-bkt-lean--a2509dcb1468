module

public import QXY.Coordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform spreading of a row current, with an exact estimate on the transverse cost. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n d a b : ℕ}

def profile (d t : ℕ) : ℝ := if t < d then ((t:ℝ)+1)/d - 1 else 0

theorem profile_increment (d t : ℕ) :
    |profile d t - profile (d+1) t| ≤ ((d+1:ℕ):ℝ)⁻¹ := by
  by_cases ht : t < d
  · have hu : (t:ℝ)+1 ≤ d := by exact_mod_cast ht
    have hd : 0 < (d:ℝ) := by linarith [(Nat.cast_nonneg (α:=ℝ) t)]
    rw [profile,profile,ite_eq_left ht,ite_eq_left (by omega),Nat.cast_add,Nat.cast_one,
      sub_sub_sub_cancel_right,abs_le]
    constructor <;> field_simp <;> linarith [(Nat.cast_nonneg (α:=ℝ) t)]
  by_cases he : t = d
  · subst t
    simp only [profile,lt_self_iff_false,ite_false,Nat.lt_succ_self,ite_true,Nat.cast_succ,
      div_self (by positivity : (d:ℝ)+1 ≠ 0),sub_self,abs_zero]
    positivity
  rw [profile,profile,ite_eq_right ht,ite_eq_right (by omega),sub_zero,abs_zero]
  positivity

theorem profile_gap (ha : a ≤ b+1) (hb : b ≤ a+1) (t : ℕ) :
    |profile a t - profile b t| ≤ ((max a b:ℕ):ℝ)⁻¹ := by
  rcases lt_trichotomy a b with h|h|h
  · rw [max_eq_right h.le,show b=a+1 by omega]
    exact profile_increment _ _
  · rw [h,sub_self,abs_zero]; positivity
  rw [max_eq_left h.le,show a=b+1 by omega,abs_sub_comm]
  exact profile_increment _ _

theorem transverse (ha : a ≤ b+1) (hb : b ≤ a+1) (h : max a b ≤ side n) :
    ∑ y : Coord n, (profile a y.val - profile b y.val)^2 ≤ (a:ℝ)⁻¹ + (b:ℝ)⁻¹ := by
  refine le_trans (b := ((max a b:ℕ):ℝ)⁻¹) ?_ ?_
  · refine le_trans (sum_le_sum ?_) (prefix_sq h)
    intro y _
    split
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (profile_gap ha hb y.val) 2
    rw [profile,profile,ite_eq_right (by omega),ite_eq_right (by omega)]
    norm_num
  rcases le_total a b with he|he
  · rw [max_eq_right he]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left he]
  exact le_add_of_nonneg_right (by positivity)

theorem spread_row (hd : d ≤ side n) (y : Coord n) :
    bit (0 < d ∧ y = 0) + (profile d y.val - profile d (y-1).val) =
      if y.val < d then (d:ℝ)⁻¹ else 0 := by
  by_cases hh : d = 0
  · simp [hh,bit,profile]
  have hd' : 0 < (d:ℝ) := by positivity
  have hp : profile d (d-1) = 0 := by
    rw [profile,ite_eq_left (by omega),Nat.cast_sub (by omega),Nat.cast_one,
      sub_add_cancel,div_self hd'.ne',sub_self]
  by_cases hy : y = 0
  · have he := prev_zero y hy
    have hx : profile d (y-1).val = 0 := by
      by_cases he' : d = side n
      · rwa [show (y-1).val=d-1 by omega]
      rw [profile,ite_eq_right (by omega)]
    rw [bit_true ⟨by omega,hy⟩,hx,hy,ZMod.val_zero,profile,ite_eq_left (by omega),
      ite_eq_left (by omega)]
    push_cast
    ring
  have h := wrap y
  have hy' : y.val ≠ 0 := fun h => hy ((ZMod.val_eq_zero _).mp h)
  have he : y.val = (y-1).val+1 := by omega
  rw [bit_false (fun h => hy h.2),zero_add]
  by_cases ht : y.val < d
  · rw [profile,profile,ite_eq_left ht,ite_eq_left (by omega),ite_eq_left ht,he,Nat.cast_succ]
    ring
  by_cases ht' : y.val = d
  · rw [ite_eq_right ht,show (y-1).val=d-1 by omega,hp,profile,ite_eq_right ht,sub_zero]
  rw [profile,profile,ite_eq_right ht,ite_eq_right (by omega),ite_eq_right ht,sub_zero]

end QXY.Dipole
