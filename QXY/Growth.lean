module

public import QXY.PageLaw
public import QXY.Ceiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common scalar shift couples two ceilings at the level of nonnegative word weights. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Ray

variable {m k n ν : ℕ} {s β : ℝ} {u : Site n → ℝ} {w : Arc n → ℝ}
  {A : Op m n} {B : Op k n}

theorem field_scale (m ν : ℕ) (β : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) :
    β • field m ν u w = box ν (fun x => β*u x) (traffic m (fun e => β*w e)) := by
  simp only [field,box,smul_add,pinning,traffic,Finset.smul_sum,smul_smul,mul_neg]

theorem field_standard (m n ν : ℕ) (β : ℝ) :
    β • field m ν (standard n) (pureRate n) = bath m n ν β := by
  simp only [field_scale,pureRate,standard,mul_one,bath_eq]

@[simp] theorem unit_factors (v : List (Arc n)) : factor (pureRate n) v = 1 := by
  unfold pureRate
  rw [factor_const,one_pow]

theorem standard_sum (hs : Height m ν s) (hb : 0 ≤ β) (ha : PositiveEntries A) :
    HasSum (contribution ν s β (standard n) A) (exp (bath m n ν β) * A).trace := by
  have h := contribution_sum hs hb (standard_slots n)
    (show ∀ e, 0 ≤ pureRate n e from fun _ => zero_le_one) ha
  simpa only [field_standard,unit_factors,mul_one] using h

def spiral (m n ν : ℕ) (s β : ℝ) :=
  contribution ν s β (standard n) (1 : Op m n)

theorem spiral_sum (hs : Height m ν s) (hb : 0 ≤ β) (n : ℕ) :
    HasSum (spiral m n ν s β) (partition m n ν β) := by
  simpa only [mul_one,partition,spiral,bath] using standard_sum hs hb (positive_one (I := State m n))

theorem spiral_nn (hs : Height m ν s) (hb : 0 ≤ β) (p : Page n) :
    0 ≤ spiral m n ν s β p :=
  contribution_nn hs hb (standard_slots _) positive_one p

theorem spiral_weight (hs : Height m ν s) (hb : 0 ≤ β) (n : ℕ) :
    Weight (spiral m n ν s β) := ⟨spiral_nn hs hb,(spiral_sum hs hb n).summable⟩

theorem spiral_tilt (hs : Height m ν s) (hb : 0 ≤ β) (hw : ∀ e, 0 ≤ w e) :
    HasSum (fun p => spiral m n ν s β p * factor w (hops p))
      (exp (box ν (fun _ : Site n => β) (traffic m (fun e => β*w e)))).trace := by
  simpa only [spiral,field_scale,standard,mul_one] using
    contribution_sum hs hb (standard_slots _) hw positive_one

theorem contribution_le {h : m ≤ k} (hs : Height k ν s) (hb : 0 ≤ β) (hu : Slots u)
    (ha : PositiveEntries A) (hk : PositiveEntries B) (he : Below h A B) (p : Page n) :
    contribution ν s β u A p ≤ contribution ν s β u B p := by
  have hr := run_nn hs hu (script p)
  exact mul_le_mul_of_nonneg_left (((below_run h hs hu _).mul he hr ha hk).trace
    (hr.mul hk)) (prefactor_nn hb ..)

theorem spiral_le (h : m ≤ k) (hs : Height k ν s) (hb : 0 ≤ β) (p : Page n) :
    spiral m n ν s β p ≤ spiral k n ν s β p :=
  contribution_le hs hb (standard_slots _) positive_one positive_one (below_one h _) p

theorem partition_mono (n ν : ℕ) (hb : 0 ≤ β) : Monotone (fun m => partition m n ν β) := by
  intro m k h
  have hs := high_self k ν
  exact hasSum_le (spiral_le h hs hb) (spiral_sum (hs.drop h) hb n) (spiral_sum hs hb n)

theorem numerator_mono (ν : ℕ) (hb : 0 ≤ β) (x : Site n) :
    Monotone (fun m => numerator m ν β x) := by
  intro m k h
  have hs := high_self k ν
  exact hasSum_le (contribution_le hs hb (standard_slots _) (move_nn m 0 x)
    (move_nn k 0 x) (below_move h 0 x)) (standard_sum (hs.drop h) hb (move_nn m 0 x))
      (standard_sum hs hb (move_nn k 0 x))

end QXY.Bose
