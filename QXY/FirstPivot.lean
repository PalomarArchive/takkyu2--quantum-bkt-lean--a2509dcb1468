module

public import QXY.CascadeLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The contribution obtained by singling out each occurrence in a tensor power. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

def dot (S : Finset I) (w f g : I → ℝ) := avg S w fun i => f i * g i

theorem dot_comm (S : Finset I) (w f g : I → ℝ) :
    dot S w f g = dot S w g f := avg_congr fun _ _ => mul_comm ..

theorem pivot_pair (S : Finset I) (w f : I → ℝ) (b : I → I → ℝ) (d : I → ℝ) (m : ℕ) :
    draws S w (m+1) (fun L => chain f L * pivot b d L) =
      ((m:ℝ)+1) * avg S w (fun j => f j * d j * dot S w f (b j)^m) := by
  induction m generalizing d with
  | zero => simp [draws,chain,pivot]
  | succ m ih =>
    have hx (i : I) (L : List I) :
        chain f (i::L) * pivot b d (i::L) =
        f i*d i*(chain f L * chain (b i) L) +
          f i*(chain f L*pivot b (fun j => d j*b j i) L) := by
      rw [chain,pivot]; ring
    rw [draws]
    simp only [hx,draws_add,draws_mul,pair_moment,ih,avg_add]
    have he : avg S w (fun i => f i * ((↑m + 1) * avg S w
        (fun j => f j * (d j*b j i) * dot S w f (b j)^m))) =
        (↑m + 1) * avg S w (fun j => f j*d j * dot S w f (b j)^(m+1)) := by
      simp only [← avg_mul]
      rw [avg_comm]
      refine avg_congr fun j _ => ?_
      rw [pow_succ]
      simp only [dot,← avg_mul]
      exact avg_congr fun i _ => by ring
    rw [he,Nat.cast_add_one]
    unfold dot
    ring

theorem pivot_mean (S : Finset I) (w : I → ℝ) (b : I → I → ℝ) (d : I → ℝ) (m : ℕ) :
    draws S w (m+1) (pivot b d) =
      ((m:ℝ)+1) * avg S w (fun j => d j * avg S w (b j)^m) := by
  have h (L : List I) : chain (fun _ : I => (1:ℝ)) L = 1 := by
    induction L <;> simp_all [chain]
  simpa only [h,one_mul,dot] using pivot_pair S w (fun _ => 1) b d m

end QXY.Cascade
