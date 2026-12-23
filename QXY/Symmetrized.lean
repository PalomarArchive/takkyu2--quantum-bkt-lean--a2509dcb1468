module

public import QXY.ThirdAverage
public import QXY.GramPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform moment bounds for a distinguished letter and a random list. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

def mixed (b : I → I → ℝ) (i : I) (L : List I) :=
  chain (b i) L + pivot b (fun j => b j i) L

namespace Pattern
variable (h : Pattern S b e) (p : ChanceVec S w) (hi : i ∈ S)
include h p hi

theorem first (hm : 3 ≤ m) :
    |draws S w m (mixed b i)| ≤ 1+(m:ℝ)/3 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
  unfold mixed
  rw [draws_add,chain_moment,pivot_mean]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (p.abs (h.bounded _ hi))
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((↑(n+2):ℝ)+1))]
  have hh (j : I) (hj : j ∈ S) :
      |b j i * avg S w (b j)^(n+2)| ≤ (avg S w (b j))^2 :=
    square_absorb (h.bounded _ hj _ hi) (p.abs (h.bounded j hj)) (by omega)
  have he : |avg S w (fun j => b j i * avg S w (b j)^(n+2))| ≤ 1/3 := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans (sum_le_sum ?_) (h.row_third p)
    intro j hj
    rw [abs_mul,abs_of_nonneg (p.nn _ hj)]
    exact mul_le_mul_of_nonneg_left (hh _ hj) (p.nn _ hj)
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by push_cast; ring)

theorem second (hm : 3 ≤ m) :
    draws S w m (fun L => mixed b i L ^ 2) ≤ 1+5/3*m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hm
  let d := fun j => b j i
  have hd (j : I) (hj : j ∈ S) : |d j| ≤ 1 := h.bounded j hj i hi
  have hp : draws S w (n+3) (fun L => chain (b i) L * chain (b i) L) ≤ 1 := by
    rw [pair_moment]
    exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.product_abs p hi hi))
  have hg : draws S w (n+3) (fun L => chain (b i) L*pivot b d L) ≤
      ((n:ℝ)+3)/3 := by
    rw [pivot_pair]
    exact (mul_le_mul_of_nonneg_left
      (h.coupling p hi hd (m:=n+2) (by omega)) (by positivity)).trans_eq (by push_cast; ring)
  have he (L) : mixed b i L^2 = chain (b i) L * chain (b i) L +
      2*(chain (b i) L * pivot b d L) + (pivot b d L)^2 := by
    unfold mixed d
    ring
  simp only [he,draws_add,draws_mul]
  have hs := h.pivot_square p hd (n+1)
  unfold ms at hs
  push_cast at hs ⊢
  linarith only [hs,hp,hg]

end Pattern

end QXY.Cascade
