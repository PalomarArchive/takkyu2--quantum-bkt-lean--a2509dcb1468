module

public import QXY.Stagger
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A generating function for visits to a subinterval of the uniform grid. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray
variable {d k a j : ℕ} {s : Slot d}

def visits (C : Finset (Fin (ticks d))) (v : Times d k) := (univ.filter fun i => v i ∈ C).card

theorem visit_product (C : Finset (Fin (ticks d))) (v : Times d k) :
    (8:ℝ)^visits C v = ∏ i, if v i ∈ C then (8:ℝ) else 1 := by
  rw [← prod_filter,prod_const]
  rfl

theorem visit_weight (C : Finset (Fin (ticks d))) :
    (∑ i : Fin (ticks d), if i ∈ C then (8:ℝ) else 1) = ticks d+7*(C.card:ℝ) := by
  have he (i : Fin (ticks d)) : (if i ∈ C then (8:ℝ) else 1) =
      1+7*(if i ∈ C then 1 else 0) := by split <;> norm_num
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,sum_boole,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,show univ.filter (· ∈ C) = C by ext; simp]

theorem visit_mgf (C : Finset (Fin (ticks d))) (hc : 7*C.card = j*ticks d) :
    uniform (Times d k) (fun v => (8:ℝ)^visits C v) = ((j:ℝ)+1)^k := by
  change (∑ v : Times d k, (8:ℝ)^visits C v) / (Fintype.card (Times d k):ℝ) = _
  simp_rw [visit_product]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun i => if i ∈ C then (8:ℝ) else 1)]
  simp only [visit_weight,prod_const,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have he : 7*(C.card:ℝ) = j*(ticks d:ℝ) := by exact_mod_cast hc
  rw [he,← div_pow,show ((ticks d:ℝ)+j*ticks d)/ticks d = j+1 by
    have := NeZero.pos (ticks d)
    field_simp; ring]

def gateIndex (d j : ℕ) := j*(ticks d/7)

theorem index_eq (hd : 7 ≤ d) (j : ℕ) : 7*gateIndex d j = j*ticks d := by
  rw [gateIndex,mul_left_comm,ticks,Nat.mul_div_cancel' (Nat.dvd_factorial (by decide : 0 < 7) hd)]

def band (d j : ℕ) (rev : Bool) :=
  univ.filter fun i : Fin (ticks d) => if rev then ticks d-gateIndex d j ≤ i.val else i.val < gateIndex d j

theorem band_size (hd : 7 ≤ d) (hj : 1 ≤ j) (hu : j ≤ 3) (b : Bool) :
    7*(band d j b).card = j*ticks d := by
  have h := index_eq hd j
  have hh := NeZero.pos (ticks d)
  have hl : 0 < gateIndex d j := by
    have hp := Nat.mul_pos hj hh
    omega
  have hu' : gateIndex d j < ticks d := by
    have hp := Nat.mul_le_mul_right (ticks d) hu
    omega
  cases b
  · have he : band d j false = Iio (⟨gateIndex d j, hu'⟩ : Fin (ticks d)) := by
      ext; simp [band,Fin.lt_def]
    rw [he,Fin.card_Iio]
    exact h
  have he : band d j true = Ici (⟨ticks d-gateIndex d j,by omega⟩ : Fin (ticks d)) := by
    ext; simp [band,Fin.le_def]
  rw [he,Fin.card_Ici]
  change 7*(ticks d-(ticks d-gateIndex d j)) = _
  omega

end QXY.Mark
