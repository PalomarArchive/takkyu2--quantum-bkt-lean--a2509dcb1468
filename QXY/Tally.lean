module

public import QXY.Push
public import QXY.ClockKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Marking an event in a Poisson vector of prescribed size. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {I : Type} [Fintype I] [DecidableEq I] {l : ℕ}

def volumeOf (k : I → ℕ) := ∑ i, k i

def addOne (a : I) (k : I → ℕ) : I → ℕ := fun i => if i = a then k i + 1 else k i
def takeOne (a : I) (k : I → ℕ) : I → ℕ := fun i => if i = a then k i - 1 else k i

def packet (t : ℝ) (k : I → ℕ) := ∏ i, poisson t (k i)

def layer (I : Type) [Fintype I] [DecidableEq I] (l : ℕ) : Finset (I → ℕ) :=
  (Fintype.piFinset (fun _ : I => range (l+1))).filter (fun k => volumeOf k = l)

theorem volume_add (a : I) (k : I → ℕ) : volumeOf (addOne a k) = volumeOf k + 1 := by
  have he : ∀ i, addOne a k i = k i + if i = a then 1 else 0 := by
    intro i
    by_cases hi : i = a <;> simp [addOne,hi]
  simp [volumeOf,he,sum_add_distrib]

omit [DecidableEq I] in
theorem le_volume (k : I → ℕ) (i : I) : k i ≤ volumeOf k :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

@[simp] theorem mem_layer {k : I → ℕ} : k ∈ layer I l ↔ volumeOf k = l := by
  rw [layer,mem_filter,Fintype.mem_piFinset]
  exact ⟨And.right,fun h => ⟨fun i => mem_range.mpr (Nat.lt_succ_of_le
    ((le_volume k i).trans_eq h)),h⟩⟩

theorem layer_zero (I : Type) [Fintype I] [DecidableEq I] : layer I 0 = {0} := by
  ext k
  rw [mem_layer,mem_singleton]
  constructor
  · intro h
    exact funext fun i => Nat.eq_zero_of_le_zero ((le_volume k i).trans_eq h)
  rintro rfl
  simp [volumeOf]

omit [Fintype I] in
theorem delete_add (a : I) (k : I → ℕ) : takeOne a (addOne a k) = k := by
  ext i
  by_cases h : i = a <;> simp [takeOne,addOne,h]

omit [Fintype I] in
theorem add_delete (a : I) (k : I → ℕ) (h : 0 < k a) : addOne a (takeOne a k) = k := by
  ext i
  by_cases he : i = a <;> simp [takeOne,addOne,he]
  omega

theorem poisson_step (t : ℝ) (k : ℕ) : ((k:ℝ)+1)*poisson t (k+1) = t*poisson t k := by
  rw [poisson,poisson,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  field_simp

theorem packet_mark (t : ℝ) (k : I → ℕ) (a : I) :
    ((addOne a k a:ℕ):ℝ) * packet t (addOne a k) = t * packet t k := by
  unfold packet
  rw [← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase _ (fun i => poisson t (k i)) (mem_univ a),
    ← mul_assoc,← mul_assoc,show addOne a k a = k a+1 by simp [addOne],Nat.cast_add_one,
    poisson_step]
  congr 1
  exact prod_congr rfl fun i hi => by rw [addOne,ite_eq_right (mem_erase.mp hi).1]

theorem count_mark (t : ℝ) (a : I) (l : ℕ) (f : (I → ℕ) → ℝ) :
    ∑ k ∈ layer I (l+1), (k a:ℝ)*(packet t k*f k) =
      t * ∑ k ∈ layer I l, packet t k * f (addOne a k) := by
  let s := (layer I (l+1)).filter (fun k => 0 < k a)
  have hh (k : I → ℕ) (hk : k ∈ s) := add_delete a k (mem_filter.mp hk).2
  rw [← sum_subset (show s ⊆ layer I (l+1) from filter_subset ..) ?_,mul_sum]
  · symm
    refine sum_bij' (fun k _ => addOne a k) (fun k _ => takeOne a k)
      (fun k hk => ?_) (fun k hk => ?_) (fun k _ => delete_add a k) hh ?_
    · exact mem_filter.mpr ⟨by rw [mem_layer,volume_add,mem_layer.mp hk],by simp [addOne]⟩
    · apply mem_layer.mpr
      have he := volume_add a (takeOne a k)
      rw [hh k hk, mem_layer.mp (mem_filter.mp hk).1] at he
      omega
    intro k _
    rw [← mul_assoc,← mul_assoc,packet_mark]
  intro k hk he
  have h : k a = 0 := Nat.eq_zero_of_not_pos fun h₁ => he (mem_filter.mpr ⟨hk,h₁⟩)
  rw [h,Nat.cast_zero,zero_mul]

end QXY.Ray
