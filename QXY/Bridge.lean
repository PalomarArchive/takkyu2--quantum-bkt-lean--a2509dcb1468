module

public import QXY.HS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Leave two equal propagation intervals for the Hilbert-Schmidt estimate.
The other factors only need operator bounds. -/

@[expose] public section
noncomputable section

open Classical Matrix

namespace QXY

variable {I : Type} [Fintype I] [DecidableEq I]
  {T P Q X Y : Matrix I I ℂ} {a b d e t : ℕ} {u v M : ℝ}

def spanTrace (T P Q X Y : Matrix I I ℂ) (a b : ℕ) :=
  (T^a * P * X * (T^b * Q) * Y).trace

theorem span_swap (T P Q X Y : Matrix I I ℂ) (a b : ℕ) :
    spanTrace T P Q X Y a b = spanTrace T Q P Y X b a := by
  rw [spanTrace,spanTrace,Matrix.mul_assoc (T^a * P * X),trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem span_factor (h : Commute T P) (he : a = d + t + t) :
    spanTrace T P Q X Y a b =
      ((T^d * P * (T^t * X)) * (T^b * Q * (Y * T^t))).trace := by
  have key : T^a * P = T^t * ((T^d * P) * T^t) := by
    rw [he,show d + t + t = t + (d+t) by omega,pow_add,pow_add]
    simp only [Matrix.mul_assoc,(h.pow_left t).eq]
  rw [spanTrace,key]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (T^t)]
  simp only [Matrix.mul_assoc]

theorem bridge_bound (h : Commute T P) (he : a = d + t + t)
    (hp : HBound (T^d * P) u) (hq : HBound (T^b * Q) v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ M)
    (hx : hs (T^t * X) ≤ M) (hy : hs (Y * T^t) ≤ M) :
    ‖spanTrace T P Q X Y a b‖ ≤ u * v * M := by
  rw [span_factor h he]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  refine (trace_cs _ _).trans ?_
  have hx' := (hp _).trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  have hy' := (hq _).trans (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  refine (mul_le_mul hx' hy' (hs_nn _) (by positivity)).trans_eq ?_
  ring

def BothSides (T X : Matrix I I ℂ) (t : ℕ) (M : ℝ) :=
  hs (T^t * X) ≤ M ∧ hs (X * T^t) ≤ M

theorem span_decay {z q : ℝ} (hz : 0 < z) (hq : 0 < q) (hq' : q ≤ 1)
    (h : Commute T P) (k : Commute T Q)
    (hp : ∀ i : ℕ, HBound (T^i * P) ((z*q)^i)) (hr : ∀ i : ℕ, HBound (T^i * Q) (z^i))
    (hm : 0 ≤ M) (hx : BothSides T X t M) (hy : BothSides T Y t M)
    (hd : d ≤ a) (he : 2*t ≤ b ∨ 2*t + d ≤ a) :
    ‖spanTrace T P Q X Y a b‖ ≤ z^(a+b-2*t) * q^d * M := by
  rcases he with he|he
  · rw [span_swap]
    refine (bridge_bound k (show b = (b-2*t) + t + t by omega)
      (hr _) (hp _) (by positivity) (by positivity) hm hy.1 hx.2).trans ?_
    rw [mul_pow,← mul_assoc,← pow_add,show b-2*t+a = a+b-2*t by omega]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.le hq' hd) (by positivity)) hm
  refine (bridge_bound h (show a = (a-2*t) + t + t by omega)
    (hp _) (hr _) (by positivity) (by positivity) hm hx.1 hy.2).trans ?_
  rw [mul_pow,mul_right_comm _ _ (z^b),← pow_add,show a-2*t+b = a+b-2*t by omega]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hq.le hq' (by omega : d ≤ a-2*t)) (by positivity)) hm

end QXY
