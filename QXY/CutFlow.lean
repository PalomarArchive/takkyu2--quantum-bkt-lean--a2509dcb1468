module

public import QXY.Bridge
public import QXY.Restricted
import Mathlib.Tactic.Positivity

/-! A unit-spin insertion forces nonzero flow on one side of the marked column. -/

@[expose] public section
noncomputable section

open Classical Matrix

namespace QXY

variable {m p k a b t : ℕ} {c z q M : ℝ}

def pickFlow (p k : ℕ) (h : Bool) : Mat (Record p k) ℂ :=
  diagonal (fun i => if decide (flow i ≠ 0) = h then 1 else 0)

theorem pick_comm (m p k : ℕ) (c : ℝ) (h : Bool) :
    Commute (TM m p k c 0) (pickFlow p k h) := by
  change _ * _ = _ * _
  ext i j
  rw [pickFlow,mul_diagonal,diagonal_mul]
  by_cases he : TM m p k c 0 i j = 0
  · simp [he]
  rw [tm_flow m he,mul_comm]

theorem pick_bound (p k : ℕ) (h : Bool) : HBound (pickFlow p k h) 1 := by
  let f : Record p k → ℝ := fun i => if decide (flow i ≠ 0) = h then 1 else 0
  have hf : pickFlow p k h = diagonal (fun i => (f i:ℂ)) := by
    simp [pickFlow,f,apply_ite Complex.ofReal]
  rw [hf]
  apply hbound_diag
  intro i
  unfold f
  split <;> simp

theorem pick_nonzero (m p k : ℕ) (c : ℝ) (hn : a ≠ 0) :
    TM m p k c 0 ^ a * pickFlow p k true = outTM m p k c ^ a := by
  rw [((pick_comm m p k c true).pow_left a).eq]
  ext i j
  rw [pickFlow,diagonal_mul,outTM_pow m p k c hn]
  by_cases h : flow i = 0 <;> simp [h]

theorem insertion_split (m k : ℕ) (c : ℝ) (x : Coord p) (i : Bool) :
    insertionMat m k c x i =
      pickFlow p k true * insertionMat m k c x i +
      pickFlow p k false * insertionMat m k c x i * pickFlow p k true := by
  ext s t
  rw [Matrix.add_apply,pickFlow,pickFlow,mul_diagonal,diagonal_mul,diagonal_mul]
  by_cases he : insertionMat m k c x i s t = 0
  · simp [he]
  by_cases hs : flow s = 0
  · have ht : flow t ≠ 0 := by rw [insertionFlow m c x i he,hs]; cases i <;> simp [signStep]
    simp [hs,ht]
  simp [hs]

theorem trace_split (m k : ℕ) (c : ℝ) (x : Coord p) (i : Bool)
    (Y : Mat (Record p k) ℂ) (a b : ℕ) :
    (TM m p k c 0 ^ a * insertionMat m k c x i * TM m p k c 0 ^ b * Y).trace =
      spanTrace (TM m p k c 0) (pickFlow p k true) 1 (insertionMat m k c x i) Y a b +
      spanTrace (TM m p k c 0) (pickFlow p k false) (pickFlow p k true)
        (insertionMat m k c x i) Y a b := by
  conv_lhs => rw [insertion_split m k c x i,mul_add,add_mul,add_mul,trace_add]
  have he := ((pick_comm m p k c true).pow_left b).eq
  simp only [spanTrace,mul_one,he,← Matrix.mul_assoc]

theorem flow_trace_bound {x : Coord p} {i : Bool} {Y : Mat (Record p k) ℂ}
    (hz : 0 < z) (hq : 0 < q) (hq' : q ≤ 1)
    (ht : HBound (TM m p k c 0) z) (ho : HBound (outTM m p k c) (z*q))
    (hm : 0 ≤ M) (hx : BothSides (TM m p k c 0) (insertionMat m k c x i) t M)
    (hy : BothSides (TM m p k c 0) Y t M) (hab : 6*t ≤ a+b) :
    ‖(TM m p k c 0 ^ a * insertionMat m k c x i * TM m p k c 0 ^ b * Y).trace‖ ≤
      2 * (z^(a+b-2*t) * q^(min a b) * M) := by
  have hp (d : ℕ) : HBound (TM m p k c 0 ^ d * pickFlow p k true) ((z*q)^d) := by
    by_cases hd : d = 0
    · rw [hd,pow_zero,pow_zero,one_mul]; exact pick_bound p k true
    rw [pick_nonzero m p k c hd]
    exact ho.pow d
  have hu (d : ℕ) : HBound (TM m p k c 0 ^ d * pickFlow p k false) (z^d) := by
    simpa only [mul_one] using (ht.pow d).mul (pick_bound p k false)
  rw [trace_split,span_swap _ (pickFlow _ _ false),two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact span_decay hz hq hq' (pick_comm ..) (Commute.one_right _) hp
      (fun d => by rw [mul_one]; exact ht.pow d) hm hx hy (min_le_left ..) (by omega)
  rw [add_comm a b]
  exact span_decay hz hq hq' (pick_comm ..) (pick_comm ..) hp hu hm hy hx
    (min_le_right ..) (by omega)

end QXY
