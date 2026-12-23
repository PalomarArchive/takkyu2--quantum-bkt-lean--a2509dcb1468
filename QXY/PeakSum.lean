module

public import QXY.Bill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform sum for either orientation and for the two diagonals. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n W A k : ℕ} {i : Scale} {H : ℝ}

def width (c x : Site n) : ℝ := 2*dist c x+1

theorem width_volume (c : Site n) (v : ℝ) :
    ∑ x, bit (width c x ≤ v) ≤ v^2 := by
  let S := univ.filter fun x => width c x ≤ v
  have he : ∑ x, bit (width c x ≤ v) = (S.card:ℝ) := by
    simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [he]
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]; exact sq_nonneg _
  obtain ⟨y,hy,hm⟩ := exists_max_image S (dist c) h
  have hh : S ⊆ disk c (dist c y) := fun x hx => mem_disk.mpr (hm _ hx)
  have ha : (S.card:ℝ) ≤ (2*dist c y+1:ℝ)^2 := by
    exact_mod_cast (card_le_card hh).trans (disk_card _ _)
  exact ha.trans (pow_le_pow_left₀ (by unfold width; positivity) (mem_filter.mp hy).2 2)

theorem cover_sum (hw : 0 < W) (c : Site n) (H : ℝ) :
    ∑ x, coverCost H W (width c x) ≤ 16*H^2 := by
  simp only [coverCost,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (width_volume _ _) (sq_nonneg _)).trans_eq ?_
  have : 0 < (W:ℝ) := by exact_mod_cast hw
  field_simp
  ring

theorem bill_sum (hw : 0 < W) (c : Site n) (k : ℕ) (H : ℝ) :
    ∑ x, bill H k W (width c x) ≤ (3*(k:ℝ)+1)*(4*H^2) := by
  induction k generalizing W with
  | zero => simp [bill]; positivity
  | succ k ih =>
    cases k with
    | zero =>
      simp only [bill,zero_add,Nat.cast_one]
      linarith [cover_sum hw c H]
    | succ k =>
      simp only [bill.eq_3,sum_add_distrib,← mul_sum,Nat.cast_succ]
      have he := ih (W := 2*W) (by omega)
      push_cast at he
      linarith [cover_sum hw c H]

def cone (s : Metric n i) (c : Site n) (A W k : ℕ) (x : Plane) :=
  peak k A W (rangeTo s c x)

theorem cone_bound (s : Metric n i) (c x : Site n)
    {y : Plane} (hy : sep (pick x) y ≤ 1) : width c x ≤ 2*(i.D*rangeTo s c y+i.B)+3 := by
  have h₁ : dist (project n y) x ≤ 1 := by
    rw [dist_symm]
    exact (dist_le (project_pick _) rfl).trans hy
  have h₂ : (dist c x:ℝ) ≤ dist c (project n y) + (1:ℝ) := by
    exact_mod_cast (dist_tri c (project n y) x).trans (Nat.add_le_add_left h₁ _)
  unfold width
  linarith [rangeTo_bound s c y]

theorem cone_sum (h : Budget i A W H) (s : Metric n i) (c : Site n) (k : ℕ)
    (y z : Site n → Plane) (hy : ∀ x, sep (pick x) (y x) ≤ 1)
    (hz : ∀ x, sep (pick x) (z x) ≤ 1) (he : ∀ x, sep (y x) (z x) ≤ 1) :
    ∑ x, (cone s c A W k (y x) - cone s c A W k (z x))^2 ≤ (3*(k:ℝ)+1)*(4*H^2) := by
  refine le_trans (sum_le_sum fun x _ => ?_) (bill_sum h.pos c k H)
  obtain ⟨ht,hu⟩ := rangeTo_close s c (he x)
  refine bill_peak k h _ _ ht hu ?_
  rcases min_choice (rangeTo s c (y x)) (rangeTo s c (z x)) with eq|eq
  · rw [eq]; exact cone_bound s c x (hy x)
  rw [eq]; exact cone_bound s c x (hz x)

end QXY.Rough
