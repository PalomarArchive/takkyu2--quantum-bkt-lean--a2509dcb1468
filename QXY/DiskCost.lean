module

public import QXY.Trim
public import QXY.RollMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A deterministic charge for the change of energy, including the exclusion of sources. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n j : ℕ} {s : Roads n j} {Z : Zone n} {v v₀ : Stream n}
  {K : Mask n} {X A : Finset (Site n)} {c x : Site n} {w : Site n → ℝ}

def area (j : ℕ) : ℝ := (64 * (radius j:ℝ))^2
def growth (j : ℕ) : ℝ := ((64:ℝ)^(j+1))^2
def localSum (w : Site n → ℝ) (j : ℕ) (c : Site n) := ∑ x ∈ disk c (25*radius j), w x
def charge (w : Site n → ℝ) (j : ℕ) (X : Finset (Site n)) :=
  ∑ c ∈ X, 2 * area j * (growth j * localSum w j c)

theorem area_one (j : ℕ) : 1 ≤ area j := by
  have hr : 1 ≤ (radius j:ℝ) := by exact_mod_cast radius_pos j
  exact one_le_pow₀ (by linarith)

theorem growth_one (j : ℕ) : 1 ≤ growth j := one_le_pow₀ (one_le_pow₀ (by norm_num))

theorem area_bound (c : Site n) (j : ℕ) : ((disk c (25*radius j)).card:ℝ) ≤ area j := by
  have hh := radius_pos j
  unfold area
  exact_mod_cast (disk_card c _).trans (Nat.pow_le_pow_left
    (show 2*(25*radius j)+1 ≤ 64*radius j by omega) 2)

theorem local_nn (hw : ∀ x, 0 ≤ w x) (j : ℕ) (c : Site n) : 0 ≤ localSum w j c :=
  sum_nonneg fun x _ => hw x

theorem local_ge (hw : ∀ x, 0 ≤ w x) (h : dist c x ≤ 25*radius j) :
    w x ≤ localSum w j c :=
  single_le_sum (f:=w) (fun x _ => hw x) (mem_disk.mpr h)

theorem charge_nn (hw : ∀ x, 0 ≤ w x) (j : ℕ) (X : Finset (Site n)) :
    0 ≤ charge w j X := by
  have := area_one j
  have := growth_one j
  exact sum_nonneg fun c _ => mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (local_nn hw _ _))

theorem charge_ge (hw : ∀ x, 0 ≤ w x) (hc : c ∈ X) (h : dist c x ≤ 24*radius j) :
    w x ≤ charge w j X := by
  have := area_one j
  have := growth_one j
  refine le_trans ?_ (single_le_sum (f:=fun c => 2 * area j * (growth j * localSum w j c))
    (fun c _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (local_nn hw _ _))) hc)
  exact (local_ge hw (c:=c) (j:=j) (by omega : dist c x ≤ 25*radius j)).trans
    ((le_mul_of_one_le_left (local_nn hw j c) (growth_one j)).trans
      (le_mul_of_one_le_left (mul_nonneg (by positivity) (local_nn hw j c)) (by linarith)))

def expense (w : Site n → ℝ) (j : ℕ) (c : Site n) (e : Bond n) :=
  if e.1 ∈ disk c (25*radius j) then growth j * localSum w j c else 0

theorem expense_nn (hw : ∀ x, 0 ≤ w x) (j : ℕ) (c : Site n) (e : Bond n) :
    0 ≤ expense w j c e := by
  rw [expense]
  split
  · exact mul_nonneg (zero_le_one.trans (growth_one j)) (local_nn hw _ _)
  exact le_rfl

theorem expense_sum (hw : ∀ x, 0 ≤ w x) (j : ℕ) (X : Finset (Site n)) :
    ∑ e : Bond n, ∑ c ∈ X, expense w j c e ≤ charge w j X := by
  rw [sum_comm]
  refine sum_le_sum fun c _ => ?_
  have h := area_bound c j
  rw [Fintype.sum_prod_type]
  simp only [expense,Fintype.sum_bool,← two_mul,← mul_sum]
  rw [← sum_filter (fun x => x ∈ disk c (25*radius j)) (fun _ => growth j * localSum w j c),filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by gcongr)
    (mul_nonneg (zero_le_one.trans (growth_one j)) (local_nn hw _ _))

theorem trim_energy (hw : ∀ x, 0 ≤ w x) (hv₀ : ∀ b : Bond n, v₀ b ^ 2 ≤ w b.1)
    (h : Controlled j v₀ v) (s : Roads n j) (hh : huge n j) (ha : Spread j A)
    (hx : A ⊆ X) (hv : ∀ c ∈ A, Solenoidal v c (24*radius j)) :
    Ray.energy (trim v s A) ≤ Ray.energy v + charge w j X := by
  refine le_trans ?_ (add_le_add le_rfl (expense_sum hw j X))
  rw [Ray.energy,Ray.energy,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases he : ∀ c ∈ A, 17*radius j < dist c e.1
  · rw [no_change v s he]
    exact le_add_of_nonneg_right (sum_nonneg fun c _ => expense_nn hw _ _ _)
  push Not at he
  obtain ⟨c,hc,he⟩ := he
  obtain ⟨b,hb,ht⟩ := local_control h s hh ha hc (hv c hc) he
  refine le_add_of_nonneg_of_le (sq_nonneg _) (le_trans ?_ (single_le_sum
    (f:=fun c => expense w j c e) (fun c _ => expense_nn hw _ _ _) (hx hc)))
  rw [expense,ite_eq_left (mem_disk.mpr (by omega))]
  have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,mul_pow,sq_abs] at ht'
  exact ht'.trans (mul_le_mul_of_nonneg_left ((hv₀ b).trans (local_ge hw hb)) (sq_nonneg _))

end QXY.Dipole
