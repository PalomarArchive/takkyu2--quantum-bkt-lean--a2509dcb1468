module

public import QXY.ClockLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a large number of events we can insist on one event per time interval. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {d k T b : ℕ} {ε : ℝ}

def Evenly (s : Slot d) :=
  ∀ i : Fin s.1, (i.val:ℝ) ≤ s.1 * stamp s i ∧ s.1 * stamp s i < (i.val:ℝ)+1

def Admitted (T : ℕ) (s : Slot d) := s.1 ≤ T ∨ Evenly s

def fraction (T d k : ℕ) :=
  uniform (Times d k) (fun v => bit (Admitted T (d := d) ⟨k,v⟩))

theorem fraction_full (h : ∀ v : Times d k, Admitted T (d := d) ⟨k,v⟩) :
    fraction T d k = 1 :=
  ((uniform (Times d k)).congr (f := fun v => bit (Admitted T (d := d) ⟨k,v⟩))
    (g := fun _ => 1) fun v => bit_true (h v)).trans (Mean.const _ _)

theorem fraction_small (d : ℕ) (h : k ≤ T) : fraction T d k = 1 :=
  fraction_full fun _ => .inl h

theorem fraction_dense (T : ℕ) (h : d < k) : fraction T d k = 1 := by
  apply fraction_full
  intro v
  right
  intro i
  have hk := Nat.zero_lt_of_lt h
  change (i.val:ℝ) ≤ k * stamp (d := d) ⟨k,v⟩ i ∧
    (k:ℝ)*stamp (d := d) ⟨k,v⟩ i < (i.val:ℝ)+1
  simp only [stamp,not_le.mpr h,ite_false,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  exact ⟨le_rfl,by linarith⟩

theorem lane_lt (i : Fin k) (j : Fin b) : i.val*b + j.val < k*b := by
  calc
    _ < i.val*b + b := by omega
    _ = (i.val+1)*b := by rw [Nat.succ_mul]
    _ ≤ k*b := Nat.mul_le_mul_right _ i.isLt

def arrange (h : k*b = ticks d) (u : Fin k → Fin b) : Times d k :=
  fun i => ⟨i.val*b+(u i).val,(lane_lt i (u i)).trans_eq h⟩

theorem arrange_inj (h : k*b = ticks d) : Function.Injective (arrange h) := by
  intro u v he
  ext i
  exact Nat.add_left_cancel (congrArg Fin.val (congrFun he i))

theorem arrange_even (hk : 0 < k) (hd : k ≤ d) (hb : 0 < b) (h : k*b = ticks d)
    (u : Fin k → Fin b) : Evenly (d := d) ⟨k,arrange h u⟩ := by
  intro i
  have hw : stamp (d := d) ⟨k,arrange h u⟩ i =
      ((i.val:ℝ)*b+(u i).val)/((k:ℝ)*b) := by
    simp only [stamp,hd,ite_true,arrange,← h,Nat.cast_add,Nat.cast_mul]
  change (i.val:ℝ) ≤ k * stamp (d := d) ⟨k,arrange h u⟩ i ∧
    (k:ℝ)*stamp (d := d) ⟨k,arrange h u⟩ i < (i.val:ℝ)+1
  have hv : ∀ z : ℝ, (k:ℝ) * (z / ((k:ℝ) * b)) = z/b :=
    fun z => by rw [← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (k:ℝ) ≠ 0)]
  rw [hw,hv]
  have hl : ((u i).val:ℝ) < b := by exact_mod_cast (u i).isLt
  have hp : 0 < (b:ℝ) := by positivity
  rw [le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  linarith

theorem fraction_count (T d k : ℕ) :
    fraction T d k = ((univ.filter (fun v : Times d k =>
      Admitted T (d := d) ⟨k,v⟩)).card : ℝ) / (ticks d:ℝ)^k := by
  change (∑ v : Times d k, bit (Admitted T (d := d) ⟨k,v⟩)) /
    (Fintype.card (Times d k):ℝ) = _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  unfold bit
  rw [sum_boole]

theorem fraction_bound (T d : ℕ) (hk : 0 < k) : ((k:ℝ)^k)⁻¹ ≤ fraction T d k := by
  rcases le_or_gt k d with hd|hd
  · let b := ticks d / k
    have he : k*b = ticks d := Nat.mul_div_cancel' (Nat.dvd_factorial hk hd)
    have hb : 0 < b := Nat.div_pos (hd.trans (Nat.self_le_factorial d)) hk
    let s := univ.filter (fun v : Times d k => Admitted T (d := d) ⟨k,v⟩)
    have hs : univ.image (arrange he) ⊆ s := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _,.inr (arrange_even hk hd hb he u)⟩
    have hg := card_le_card hs
    rw [card_image_of_injective _ (arrange_inj he),card_univ,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin] at hg
    have ht := NeZero.pos (ticks d)
    have hcast : (ticks d:ℝ) = (k:ℝ)*b := by exact_mod_cast he.symm
    rw [fraction_count,le_div_iff₀ (by positivity),hcast,mul_pow,
      inv_mul_cancel_left₀ (by positivity : (k:ℝ)^k ≠ 0)]
    exact_mod_cast hg
  rw [fraction_dense T hd]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hk))

end QXY.Ray
