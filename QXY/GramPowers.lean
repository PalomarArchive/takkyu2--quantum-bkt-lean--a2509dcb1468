module

public import QXY.UnitClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positivity of powers of the Gram matrix and compensation at repeated indices. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

def form (S : Finset I) (w : I → ℝ) (b : I → I → ℝ) (d : I → ℝ) (m : ℕ) :=
  avg S w fun i => avg S w fun j => d i*d j*dot S w (b i) (b j)^m

theorem form_nonneg (hw : ∀ i ∈ S, 0 ≤ w i) (b : I → I → ℝ) (d : I → ℝ) (m : ℕ) :
    0 ≤ form S w b d m := by
  let a (L) := avg S w fun i => d i*chain (b i) L
  refine (draws_nn (m:=m) hw (F:=fun L => a L * a L) fun _ => mul_self_nonneg _).trans_eq ?_
  have he (L : List I) : a L * a L = avg S w fun i => avg S w fun j =>
      d i*d j*(chain (b i) L * chain (b j) L) := by
    unfold a
    rw [← avg_right]
    refine avg_congr fun i _ => ?_
    rw [← avg_mul]
    exact avg_congr fun j _ => by ring
  simp only [he,draws_avg,draws_mul,pair_moment,form,dot]

def sameAvg (S : Finset I) (w : I → ℝ) (b : I → I → ℝ) (d : I → ℝ) (m : ℕ) :=
  avg S w fun i => w i*(d i^2*dot S w (b i) (b i)^m)

theorem Pattern.off_signed (h : Pattern S b e) (p : ChanceVec S w)
    (d : I → ℝ) (m : ℕ) : crossAvg S w b d m ≤ sameAvg S w b d m := by
  have he : crossAvg S w b d m + form S w b (fun i => d i * e i) m =
      sameAvg S w b d m := by
    unfold crossAvg form sameAvg
    rw [← avg_add]
    refine avg_congr fun i hi => ?_
    rw [← avg_add,avg,sum_eq_single_of_mem i hi]
    · rw [h.diag _ hi]
      have hz := h.unit i hi
      linarith only [congrArg (fun r => d i^2 * r * dot S w (b i) (b i)^m * w i) hz]
    intro j hj hn
    rw [h.off _ hi _ hj (Ne.symm hn)]
    ring
  exact (le_add_of_nonneg_right (form_nonneg p.nn ..)).trans_eq he

theorem Pattern.pivot_square (h : Pattern S b e) (p : ChanceVec S w)
    (hd : ∀ i ∈ S, |d i| ≤ 1) (m : ℕ) :
    ms S w b d (m+2) ≤ (m:ℝ)+2 := by
  rw [square_exact, mul_assoc ((m:ℝ)+2),← mul_add]
  apply mul_le_of_le_one_right (by positivity)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h.off_signed p d m) (by positivity))) ?_
  unfold diagonalAvg sameAvg
  rw [← avg_mul,← avg_add]
  apply p.upper
  intro i hi
  have hp : 0 ≤ dot S w (b i) (b i) := p.lower fun _ _ => mul_self_nonneg _
  have hh := diagonal_room hp (p.nn i hi) (h.room p hi) m
  have hs : d i ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hd _ hi)
  linarith only [(mul_le_mul_of_nonneg_left hh (sq_nonneg (d i))).trans
    (by simpa using hs : d i ^ 2 * 1 ≤ 1)]

end QXY.Cascade
