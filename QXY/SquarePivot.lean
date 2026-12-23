module

public import QXY.FirstPivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Diagonal and off-diagonal parts of the second moment of the pivot sum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

def diagonalAvg (S : Finset I) (w : I → ℝ) (b : I → I → ℝ) (d : I → ℝ) (m : ℕ) :=
  avg S w fun j => (d j)^2 * dot S w (b j) (b j)^m

def crossAvg (S : Finset I) (w : I → ℝ) (b : I → I → ℝ) (d : I → ℝ) (m : ℕ) :=
  avg S w fun j => avg S w fun k => d j * d k * (b j k * b k j) * dot S w (b j) (b k)^m

variable (S : Finset I) (w : I → ℝ) (b : I → I → ℝ) (d : I → ℝ) (m : ℕ)

theorem diagonal_more :
    avg S w (fun i => diagonalAvg S w b (fun j => d j*b j i) m) =
      diagonalAvg S w b d (m+1) := by
  rw [diagonalAvg]
  unfold diagonalAvg
  rw [avg_comm]
  refine avg_congr fun j _ => ?_
  rw [pow_succ _ m]
  simp only [dot,← avg_mul]
  exact avg_congr fun i _ => by ring

theorem cross_more :
    avg S w (fun i => crossAvg S w b (fun j => d j*b j i) m) = crossAvg S w b d (m+1) := by
  unfold crossAvg
  rw [avg_comm]
  refine avg_congr fun j _ => ?_
  rw [avg_comm]
  refine avg_congr fun k _ => ?_
  rw [pow_succ]
  simp only [dot,← avg_mul]
  exact avg_congr fun i _ => by ring

def ms (S : Finset I) (w : I → ℝ) (b : I → I → ℝ) (d : I → ℝ) (m : ℕ) :=
  draws S w m (fun L => (pivot b d L)^2)

theorem square_inc : ms S w b d (m+2) =
    diagonalAvg S w b d (m+1) + 2*(m+1:ℝ)*crossAvg S w b d m +
      avg S w (fun i => ms S w b (fun j => d j*b j i) (m+1)) := by
  have he (i : I) (L : List I) :
      pivot b d (i::L)^2 = d i^2*(chain (b i) L * chain (b i) L) +
        2*d i*(chain (b i) L * pivot b (fun j => d j*b j i) L) +
          (pivot b (fun j => d j*b j i) L)^2 := by
    rw [pivot]; ring
  unfold ms
  rw [draws]
  simp only [he,draws_add,draws_mul,pivot_pair,pair_moment,avg_add]
  refine congrArg (· + _) (congrArg (_ + ·) ?_)
  unfold crossAvg
  simp only [← avg_mul]
  exact avg_congr fun i _ => avg_congr fun j _ => by ring

theorem square_exact :
    ms S w b d (m+2) =
      (m+2:ℝ)*diagonalAvg S w b d (m+1) + (m+2:ℝ)*(m+1)*crossAvg S w b d m := by
  induction m generalizing d with
  | zero =>
    have hh (d) : ms S w b d 1 = diagonalAvg S w b d 0 := by
      simp [ms,draws,pivot,diagonalAvg,chain]
    rw [square_inc]
    simp only [zero_add,hh,diagonal_more,Nat.cast_zero]
    ring
  | succ m ih =>
    rw [square_inc]
    simp only [show m.succ+1=m+2 from rfl,ih,avg_add,avg_mul,diagonal_more,cross_more,
      Nat.cast_succ]
    ring

end QXY.Cascade
