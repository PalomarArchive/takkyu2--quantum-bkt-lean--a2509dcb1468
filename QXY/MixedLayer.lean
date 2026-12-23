module

public import QXY.VisibleLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convergence in an arbitrary positive summable exterior, allowing offsets in the observed winding. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Matrix Filter Topology NormedSpace

variable {m n ν d : ℕ} {u : Site n → ℝ} {w : Arc n → ℝ} {a t : ℝ} {E : Background m n}

def joint (ν : ℕ) (t : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n)
    (E : Background m n) (z : Ray.Trial E d) :=
  E.wt z.1 * seen ν t u w q (E.first z.1) (E.last z.1) z.2

theorem joint_weight (ht : 0 ≤ t) (hu : Environment u w) (ν : ℕ) (q : Shot n)
    (E : Background m n) (d : ℕ) : Weight (joint (d:=d) ν t u w q E) := by
  have hn : ∀ z : Ray.Trial E d, 0 ≤ joint ν t u w q E z :=
    fun _ => mul_nonneg (E.law.nn _) (seen_nn ht hu ..)
  refine ⟨hn,(summable_prod_of_nonneg hn).mpr ⟨fun k =>
    (seen_weight ht hu ν q (E.first k) (E.last k) d).sum.mul_left (E.wt k),?_⟩⟩
  refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun s => hn (k,s))
    (fun k => ?_) (E.law.sum.mul_right (uniformCap m ν t u w q))
  simp only [joint,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (seen_bound ht hu ..) (E.law.nn _)

def measured (ν : ℕ) (a : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n)
    (E : Background m n) (i : Bool) (F : E.Index → ℤ → Prop) :=
  ∑' k, E.wt k * screenSum ν a u w q (E.first k) (E.last k) i (F k)

def outcome (ν : ℕ) (a : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n)
    (E : Background m n) :=
  ∑' k, E.wt k * (exp (a • field m ν u w) * endOp m ν q) (E.first k) (E.last k)

theorem joint_limit (ht : 0 ≤ t) (hu : Environment u w) (ν : ℕ) (q : Shot n)
    (E : Background m n) (i : Bool) (F : E.Index → ℤ → Prop) :
    Tendsto (fun d => ∑' z : Ray.Trial E d, joint ν t u w q E z * bit (F z.1 (wind i (reading z.2))))
      atTop (𝓝 (measured ν (duration ν t) u w q E i F)) := by
  let G (k : E.Index) := screened ν t u w q (E.first k) (E.last k) i (F k)
  have he := tendsto_tsum_of_dominated_convergence
    (f:=fun d k => E.wt k * output t (G k) d)
    (g:=fun k => E.wt k * screenSum ν (duration ν t) u w q (E.first k) (E.last k) i (F k))
    (E.law.sum.mul_right (uniformCap m ν t u w q))
    (fun k => (screen_limit ht hu ν q (E.first k) (E.last k) i (F k)).const_mul _)
    (Eventually.of_forall fun d k => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (E.law.nn _) (output_nn ht hu ..))]
      exact mul_le_mul_of_nonneg_left ((draw_envelope hu _ _ _ _ _ _).bound ht d) (E.law.nn _))
  refine he.congr fun d => ?_
  rw [((joint_weight ht hu ν q E d).mask (fun z => F z.1 (wind i (reading z.2)))).sum.tsum_prod]
  refine tsum_congr fun k => ?_
  simp only [joint,mul_assoc,tsum_mul_left]
  exact congrArg (E.wt k * ·)
    (screen_mass ht hu ν q (E.first k) (E.last k) i (F k) d).tsum_eq.symm

theorem joint_total (ht : 0 ≤ t) (hu : Environment u w) (ν : ℕ) (q : Shot n)
    (E : Background m n) :
    Tendsto (fun d => ∑' z : Ray.Trial E d, joint ν t u w q E z) atTop
      (𝓝 (outcome ν (duration ν t) u w q E)) := by
  have he := joint_limit ht hu ν q E false (fun _ _ => True)
  simp only [measured,screenSum,bit_true trivial,mul_one,
    (played_sum (duration_nn ν ht) hu ν q _ _).tsum_eq] at he
  exact he

end QXY.Bose
