module

public import QXY.Mirror
public import QXY.Flow

/-! Hermiticity, charge reflection and adjoints of one-column insertions. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Equiv
open scoped ComplexConjugate

namespace QXY

variable {m p k : ℕ}

def turn : Mark p → Mark p
  | none => none
  | some a => some (a.1,!a.2)

theorem turn_twice (x : Mark p) : turn (turn x) = x := by
  cases x <;> simp [turn]

def inverseRecord (p k : ℕ) : Perm (Record p k) :=
  (Equiv.refl _).arrowCongr (Function.Involutive.toPerm turn turn_twice)

theorem inverse_apply (s : Record p k) (i : Fin k) :
    inverseRecord p k s i = turn (s i) := rfl

theorem flow_inverse (s : Record p k) :
    flow (inverseRecord p k s) = -flow s := by
  rw [flow,flow,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [inverse_apply]
  cases s i <;> simp [turn,signal,signStep_not]

theorem weight_inverse (c : ℝ) (s : Record p k) :
    recordWeight c (inverseRecord p k s) = recordWeight c s := by
  refine prod_congr rfl fun i _ => ?_
  rw [inverse_apply]
  cases s i <;> rfl

theorem turn_spin (m : ℕ) (x : Coord p) (b : Bool) :
    Mirror (reflectSpin m (Coord p)) (siteSpin m x (!b)) (siteSpin m x b) := by
  simpa only [Bool.not_not] using mirror_spin m x (!b)

theorem gate_reverse (m : ℕ) (a b : Mark p) :
    Mirror (reflectSpin m (Coord p)) (gate (leftOp m) (rightOp m) a b)
      (gate (leftOp m) (rightOp m) b a) := by
  cases a <;> cases b
  · exact .one _
  · next x => exact turn_spin m x.1 x.2
  · next x => exact mirror_spin m x.1 x.2
  exact .zero _

theorem gate_turn (m : ℕ) (a b : Mark p) :
    Mirror (reflectSpin m (Coord p)) (gate (leftOp m) (rightOp m) (turn a) (turn b))
      (gate (leftOp m) (rightOp m) a b) := by
  cases a <;> cases b
  · exact .one _
  · next x => exact turn_spin m x.1 (!x.2)
  · next x => exact turn_spin m x.1 x.2
  exact .zero _

theorem vertical_reverse (m p k : ℕ) (c v : ℝ) :
    Mirror (reflectSpin m (Coord p)) (1 + dt k • interior m p c v) (1 + dt k • interior m p c v) :=
  (Mirror.one _).add ((mirror_network m c (vNet p) (tag_paired (vAngles v))).real _)

theorem column_reflect {A B : Mat (Column m p) ℂ} (h : Mirror (reflectSpin m (Coord p)) A B)
    (k : ℕ) (c v : ℝ) : (columnMat k c v A)ᴴ = columnMat k c v B := by
  ext s t
  have hg (i : Fin k) : Mirror (reflectSpin m (Coord p))
      (tickMap m p k c v (t i) (s i)) (tickMap m p k c v (s i) (t i)) :=
    (gate_reverse m _ _).mul (vertical_reverse m p k c v)
  have he := ((Mirror.product hg).mul h).trace
  rw [conjTranspose_apply,Complex.star_def]
  simp only [columnMat,Matrix.of_apply,cutTransfer,map_mul,he,Complex.conj_ofReal,
    starRingEnd_self_apply,mul_comm (recordWeight c t : ℂ)]

theorem tm_star (m p k : ℕ) (c v : ℝ) : (TM m p k c v).IsHermitian :=
  column_reflect (Mirror.one (reflectSpin m (Coord p))) k c v

theorem tm_reflect (m p k : ℕ) (c v : ℝ) :
    Mirror (inverseRecord p k) (TM m p k c v) (TM m p k c v) := by
  intro s t
  have hg (i : Fin k) : Mirror (reflectSpin m (Coord p))
      (tickMap m p k c v (inverseRecord p k s i) (inverseRecord p k t i))
      (tickMap m p k c v (s i) (t i)) :=
    (gate_turn m _ _).mul (vertical_reverse m p k c v)
  have he := (Mirror.product hg).trace
  simp only [TM,columnMat,cutTransfer,Matrix.of_apply,weight_inverse,mul_one,he,map_mul,Complex.conj_ofReal]

def insertionMat (m k : ℕ) (c : ℝ) (y : Coord p) (b : Bool) :=
  columnMat k c 0 (siteSpin m y b)

theorem insertionStar (m k : ℕ) (c : ℝ) (y : Coord p) (b : Bool) :
    (insertionMat m k c y b)ᴴ = insertionMat m k c y (!b) :=
  column_reflect (mirror_spin m y b) k c 0

theorem insertionFlow (m : ℕ) (c : ℝ) (y : Coord p) (b : Bool) {s t : Record p k}
    (h : insertionMat m k c y b s t ≠ 0) : flow t = flow s + signStep b :=
  column_flow (c := c) (v := 0) (carries_spin m y b) h

end QXY
