module

public import QXY.Packet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent finite clock grids conditional on a count vector. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

def ticks (d : ℕ) := d.factorial

instance (d : ℕ) : NeZero (ticks d) := ⟨(Nat.factorial_pos d).ne'⟩

abbrev Times (d k : ℕ) := Fin k → Fin (ticks d)
abbrev Slot (d : ℕ) := (k : ℕ) × Times d k
abbrev Schedule (d : ℕ) (I : Type) := I → Slot d
abbrev Timed {I : Type} (d : ℕ) (k : I → ℕ) := (i : I) → Times d (k i)

variable {I : Type} {d k : ℕ} {t : ℝ}

def emptySlot (d : ℕ) : Slot d := ⟨0,Fin.elim0⟩

def uniform (I : Type) [Fintype I] [Nonempty I] : Mean I where
  apply f := (∑ i, f i) / (Fintype.card I:ℝ)
  const a := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  add _ _ := by rw [sum_add_distrib,add_div]
  scale _ _ := by rw [← mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem uniform_equiv {J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (e : I ≃ J) (f : J → ℝ) :
    uniform J f = uniform I (fun i => f (e i)) := by
  change (∑ j, f j) / (Fintype.card J:ℝ) = (∑ i, f (e i)) / (Fintype.card I:ℝ)
  rw [e.sum_comp,Fintype.card_congr e]

def clock (t : ℝ) (s : Slot d) := poisson t s.1 / (Fintype.card (Times d s.1):ℝ)

theorem clock_nn (ht : 0 ≤ t) (s : Slot d) : 0 ≤ clock t s := by
  unfold clock poisson
  positivity

theorem clock_series (ht : 0 ≤ t) (d : ℕ) :
    HasSum (clock (d := d) t) (∑' k, poisson t k) := by
  have he : ∀ k, (∑' v : Times d k, clock t ⟨k,v⟩) = poisson t k := by
    intro k
    rw [tsum_fintype]
    change (∑ _ : Times d k, poisson t k / (Fintype.card (Times d k):ℝ)) = _
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  have hs : Summable (clock (d := d) t) := by
    refine (summable_sigma_of_nonneg (clock_nn ht)).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simp only [he]
    exact Real.summable_pow_div_factorial t
  rw [hs.hasSum_iff,hs.tsum_sigma]
  exact tsum_congr he

theorem clock_weight (ht : 0 ≤ t) (d : ℕ) : Weight (clock (d := d) t) :=
  ⟨clock_nn ht,(clock_series ht d).summable⟩

def assign (d : ℕ) (I : Type) :
    ((k : I → ℕ) × Timed d k) ≃ Schedule d I where
  toFun p i := ⟨p.1 i,p.2 i⟩
  invFun s := ⟨fun i => (s i).1,fun i => (s i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I]

def law (t : ℝ) (s : Schedule d I) := ∏ i, clock t (s i)

theorem law_weight (ht : 0 ≤ t) (d : ℕ) : Weight (law (d := d) (I := I) t) :=
  weight_product (D := fun _ => Slot d) (w := fun _ => clock t) (fun _ => clock_weight ht d)

variable [DecidableEq I]

theorem law_assign (t : ℝ) (k : I → ℕ) (v : Timed d k) :
    law t (assign d I ⟨k,v⟩) = packet t k / (Fintype.card (Timed d k):ℝ) := by
  rw [Fintype.card_pi,Nat.cast_prod]
  simp only [law,assign,Equiv.coe_fn_mk,clock,packet,prod_div_distrib]
  rfl

end QXY.Ray
