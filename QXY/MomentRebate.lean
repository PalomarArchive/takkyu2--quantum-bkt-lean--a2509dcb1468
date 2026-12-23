module

public import QXY.Symmetrized
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-sided bound with a linear dependence on the degree and no independence requirement on test values. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

theorem abs_tangent (x : ℝ) : |x| ≤ 1/5*x^2+5/4 := by
  nlinarith [sq_nonneg (|x|-5/2),sq_abs x]

theorem Pattern.tilt (h : Pattern S b e) (p : ChanceVec S w) (hi : i ∈ S)
    (hm : 3 ≤ m) :
    draws S w m (fun L => |mixed b i L|) ≤ 29/20+(m:ℝ)/3 := by
  refine le_trans (draws_mono p.nn fun L _ => abs_tangent _) ?_
  rw [draws_add,draws_mul,p.same]
  linarith only [h.second p hi hm]

theorem direction (hy : 0 ≤ y) (hu : y ≤ z) (x : ℝ) :
    z*x-z*|x| ≤ 2*(x*y) ∧ 2*(x*y) ≤ z*x+z*|x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    constructor <;> nlinarith
  rw [abs_of_nonpos h]
  constructor <;> nlinarith

def tariff (m : ℕ) : ℝ := (m:ℝ)/3+49/40

theorem Pattern.mixed_bound (h : Pattern S b e) (p : ChanceVec S w) (hi : i ∈ S)
    (hm : 3 ≤ m) {G : List I → ℝ} (hz : 0 ≤ z)
    (ht : ∀ L : List I, (∀ j ∈ L, j ∈ S) → 0 ≤ G L ∧ G L ≤ z) :
    |draws S w m (fun L => mixed b i L * G L)| ≤ z*tariff m := by
  have h₁ := draws_mono (m:=m) p.nn fun L hl =>
    (direction (ht L hl).1 (ht L hl).2 (mixed b i L)).1
  have h₂ := draws_mono (m:=m) p.nn fun L hl =>
    (direction (ht L hl).1 (ht L hl).2 (mixed b i L)).2
  simp only [draws_sub,draws_add,draws_mul] at h₁ h₂
  have hg := mul_le_mul_of_nonneg_left (h.tilt p hi hm) hz
  obtain ⟨ha,hb⟩ := abs_le.mp (h.first p hi hm)
  have hu := mul_le_mul_of_nonneg_left ha hz
  have hv := mul_le_mul_of_nonneg_left hb hz
  rw [tariff,abs_le]
  constructor <;> linarith only [h₁,h₂,hg,hu,hv]

theorem draws_weight (S : Finset I) (v w : I → ℝ) (G : List I → ℝ) (m : ℕ) :
    draws S (fun i => v i*w i) m G = draws S w m (fun L => chain v L * G L) := by
  induction m generalizing G with
  | zero => simp [draws,chain]
  | succ m ih =>
    rw [draws,draws]
    simp only [chain,mul_assoc,draws_mul,ih,avg]
    exact sum_congr rfl fun i _ => by ring

theorem draws_scale (S : Finset I) (w : I → ℝ) (z : ℝ) (G : List I → ℝ) (m : ℕ) :
    draws S (fun i => z*w i) m G = z^m*draws S w m G := by
  induction m generalizing G with
  | zero => simp [draws]
  | succ m ih =>
    rw [draws,draws,pow_succ',mul_assoc,← avg_mul,← avg_mul]
    simp only [avg,ih]
    exact sum_congr rfl fun i _ => by ring

end QXY.Cascade
