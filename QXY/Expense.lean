module

public import QXY.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A norm estimate on polynomials of zero-one arguments using signed moments. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

def mass (S : Finset I) (h : Finset I → ℝ) (T : Finset I) :=
  ∑ A ∈ S.powerset, h A * bit (T ⊆ A)

def Probe (S : Finset I) (y : ℝ) (h : Finset I → ℝ) (M : ℝ) :=
  ∀ T, |mass S h T| ≤ M*y^T.card

structure Expense (S : Finset I) (y : ℝ) (f : Finset I → ℝ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  act : ∀ {h M}, 0 ≤ M → Probe S y h M → Probe S y (fun A => h A * f A) (M*a)

theorem Expense.up (hf : Expense S y f a) (hy : 0 ≤ y) (hab : a ≤ b) : Expense S y f b :=
  ⟨hf.nn.trans hab, fun hM hp T => (hf.act hM hp T).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hM) (pow_nonneg hy _))⟩

theorem Expense.congr (hf : Expense S y f a) (he : ∀ A ⊆ S, f A = g A) : Expense S y g a := by
  refine ⟨hf.nn,fun {h M} hM hp T => ?_⟩
  have hh : mass S (fun A => h A * f A) T = mass S (fun A => h A * g A) T :=
    sum_congr rfl fun A hA => by dsimp; rw [he _ (mem_powerset.mp hA)]
  rw [← hh]
  exact hf.act hM hp T

theorem constant (S : Finset I) (y a : ℝ) : Expense S y (fun _ => a) |a| := by
  refine ⟨abs_nonneg _,fun {h M} hM hp T => ?_⟩
  have he : mass S (fun A => h A*a) T = mass S h T * a := by
    simp only [mass,sum_mul]
    exact sum_congr rfl fun _ _ => mul_right_comm ..
  rw [he,abs_mul,mul_right_comm M]
  exact mul_le_mul_of_nonneg_right (hp T) (abs_nonneg _)

theorem coordinate (S : Finset I) (hy : 1 ≤ y) (i : I) :
    Expense S y (fun A => bit (i ∈ A)) y := by
  refine ⟨le_trans zero_le_one hy,fun {h M} hM hp T => ?_⟩
  have he : mass S (fun A => h A*bit (i ∈ A)) T = mass S h (insert i T) := by
    simp only [mass,insert_subset_iff,bit_and,mul_assoc]
  rw [he,mul_assoc,← pow_succ']
  exact (hp _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hy (card_insert_le ..)) hM)

theorem Expense.add (hf : Expense S y f a) (hg : Expense S y g b) :
    Expense S y (fun A => f A+g A) (a+b) := by
  refine ⟨add_nonneg hf.nn hg.nn,fun {h M} hM hp T => ?_⟩
  simp only [mass,mul_add,add_mul,sum_add_distrib]
  exact (abs_add_le ..).trans (add_le_add (hf.act hM hp T) (hg.act hM hp T))

theorem Expense.mul (hf : Expense S y f a) (hg : Expense S y g b) :
    Expense S y (fun A => f A*g A) (a*b) := by
  refine ⟨mul_nonneg hf.nn hg.nn,fun {h M} hM hp => ?_⟩
  simpa only [mul_assoc] using hg.act (mul_nonneg hM hf.nn) (hf.act hM hp)

theorem Expense.pow (hf : Expense S y f a) (k : ℕ) :
    Expense S y (fun A => f A^k) (a^k) := by
  induction k with
  | zero => simpa using constant S y 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem Expense.eval (hf : Expense S y f a) (hy : 1 ≤ y) {A : Finset I} (ha : A ⊆ S) :
    |f A| ≤ a := by
  have hd : Probe S y (fun B => bit (B = A)) 1 := by
    intro T
    rw [mass,sum_eq_single_of_mem A (mem_powerset.mpr ha) (fun B _ hb => by
      simp [bit_false hb]),bit_true rfl,one_mul,one_mul,abs_of_nonneg (bit_nn _)]
    exact (bit_le _).trans (one_le_pow₀ hy)
  have he := hf.act zero_le_one hd ∅
  rw [mass,sum_eq_single_of_mem A (mem_powerset.mpr ha) (fun B _ hb => by
    simp [bit_false hb]),bit_true rfl,one_mul,bit_true (empty_subset _),mul_one,
    card_empty,pow_zero,mul_one,one_mul] at he
  exact he

end QXY.Mark
