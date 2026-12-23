module

public import QXY.OrderedBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite independent draws with replacement, evaluated as iterated sums. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

def avg (S : Finset I) (w : I → ℝ) (f : I → ℝ) := ∑ i ∈ S, w i * f i

def draws (S : Finset I) (w : I → ℝ) : ℕ → (List I → ℝ) → ℝ
  | 0, F => F []
  | n+1, F => avg S w fun i => draws S w n fun L => F (i::L)

def chain (f : I → ℝ) : List I → ℝ
  | [] => 1
  | i::L => f i * chain f L

def pivot (b : I → I → ℝ) (d : I → ℝ) : List I → ℝ
  | [] => 0
  | i::L => d i * chain (b i) L + pivot b (fun j => d j * b j i) L

theorem avg_add (S : Finset I) (w f g : I → ℝ) :
    avg S w (fun i => f i + g i) = avg S w f + avg S w g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (S : Finset I) (w f g : I → ℝ) :
    avg S w (fun i => f i - g i) = avg S w f - avg S w g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (S : Finset I) (w f : I → ℝ) (a : ℝ) :
    avg S w (fun i => a*f i) = a*avg S w f := by
  simp only [avg,mul_left_comm _ a,← mul_sum]

theorem avg_right (S : Finset I) (w f : I → ℝ) (a : ℝ) :
    avg S w (fun i => f i*a) = avg S w f * a := by
  simp only [avg,← mul_assoc,← sum_mul]

theorem draws_add (S : Finset I) (w : I → ℝ) (m : ℕ) (F G : List I → ℝ) :
    draws S w m (fun L => F L+G L) = draws S w m F + draws S w m G := by
  induction m generalizing F G with
  | zero => rfl
  | succ m ih => simp only [draws,ih,avg_add]

theorem draws_sub (S : Finset I) (w : I → ℝ) (m : ℕ) (F G : List I → ℝ) :
    draws S w m (fun L => F L-G L) = draws S w m F - draws S w m G := by
  induction m generalizing F G with
  | zero => rfl
  | succ m ih => simp only [draws,ih,avg_sub]

theorem draws_mul (S : Finset I) (w : I → ℝ) (m : ℕ) (F : List I → ℝ) (a : ℝ) :
    draws S w m (fun L => a * F L) = a * draws S w m F := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih => simp only [draws,ih,avg_mul]

theorem draws_right (S : Finset I) (w : I → ℝ) (m : ℕ) (F : List I → ℝ) (a : ℝ) :
    draws S w m (fun L => F L * a) = draws S w m F * a := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih => simp only [draws,ih,avg_right]

theorem draws_sum {J : Type} (S : Finset I) (w : I → ℝ) (m : ℕ) (T : Finset J) (F : J → List I → ℝ) :
    draws S w m (fun L => ∑ j ∈ T, F j L) = ∑ j ∈ T, draws S w m (F j) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [draws,avg,ih,mul_sum]
    rw [sum_comm]

theorem draws_avg {J : Type} (S : Finset I) (w : I → ℝ) (m : ℕ) (T : Finset J)
    (d : J → ℝ) (F : J → List I → ℝ) :
    draws S w m (fun L => avg T d (fun j => F j L)) =
      avg T d (fun j => draws S w m (F j)) := by
  unfold avg
  rw [draws_sum]
  simp only [draws_mul]

theorem chain_prod (f g : I → ℝ) (L : List I) :
    chain f L * chain g L = chain (fun i => f i * g i) L := by
  induction L with
  | nil => simp [chain]
  | cons i L ih => rw [chain,chain,chain,← ih]; ring

theorem chain_moment (S : Finset I) (w f : I → ℝ) (m : ℕ) :
    draws S w m (chain f) = (avg S w f)^m := by
  induction m with
  | zero => simp [draws,chain]
  | succ m ih => rw [draws]; simp only [chain,draws_mul,ih,avg_right,pow_succ']

theorem pair_moment (S : Finset I) (w f g : I → ℝ) (m : ℕ) :
    draws S w m (fun L => chain f L * chain g L) = (avg S w fun i => f i*g i)^m := by
  simp only [chain_prod,chain_moment]

end QXY.Cascade
