module

public import QXY.Twist
import Mathlib.Tactic.Positivity

/-! Ordered hopping words, allowing arbitrary nonnegative couplings and a terminal insertion. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace QXY

variable {m n l : ℕ}

/-- The noncommuting counterpart of the multinomial expansion. -/
theorem ordered_pow {A I : Type} [Semiring A] [Fintype I] (f : I → A) (l : ℕ) :
    (∑ a, f a) ^ l = ∑ u : Fin l → I, ((List.ofFn u).map f).prod := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', ih, Finset.sum_mul,
      ← Equiv.sum_comp (Fin.consEquiv (n := l) fun _ => I), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_cons, List.map_cons, List.prod_cons, Finset.mul_sum]

def chain (m : ℕ) (u : List (Arc n)) : Op m n := (u.map (hop m)).prod

theorem chain_nil (m n : ℕ) : chain (n := n) m [] = 1 := rfl

theorem chain_cons (m : ℕ) (a : Arc n) (u : List (Arc n)) :
    chain m (a :: u) = hop m a * chain m u := rfl

theorem chain_append (m : ℕ) (u v : List (Arc n)) :
    chain m (u ++ v) = chain m u * chain m v := by
  simp [chain]

theorem chain_nn (m : ℕ) (u : List (Arc n)) : PositiveEntries (chain m u) := by
  induction u with
  | nil => exact positive_one
  | cons a _ h => exact (hop_nn m a).mul h

def factor (w : Arc n → ℝ) (u : List (Arc n)) : ℝ := (u.map w).prod

theorem factor_nn {w : Arc n → ℝ} (hw : ∀ a, 0 ≤ w a) (u : List (Arc n)) :
    0 ≤ factor w u := by
  induction u with
  | nil => exact zero_le_one
  | cons a _ h => exact mul_nonneg (hw a) h

theorem factor_const (c : ℝ) (u : List (Arc n)) :
    factor (fun _ => c) u = c ^ u.length := by
  induction u with
  | nil => simp [factor]
  | cons a u h => rw [List.length_cons, pow_succ', ← h]; rfl

theorem factor_chain (m : ℕ) (w : Arc n → ℝ) (u : List (Arc n)) :
    (u.map fun a => w a • hop m a).prod = factor w u • chain m u := by
  induction u with
  | nil => simp [factor, chain_nil]
  | cons a u h =>
    rw [List.map_cons, List.prod_cons, h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rfl

/-- Unnormalized weight of a single word, with its time simplex volume. -/
def wt (w : Arc n → ℝ) (B : Op m n) (u : List (Arc n)) : ℝ :=
  (u.length.factorial : ℝ)⁻¹ * (factor w u * (chain m u * B).trace)

theorem wt_nn {w : Arc n → ℝ} (hw : ∀ a, 0 ≤ w a) {B : Op m n} (hB : PositiveEntries B)
    (u : List (Arc n)) : 0 ≤ wt w B u :=
  mul_nonneg (by positivity)
    (mul_nonneg (factor_nn hw u) ((chain_nn m u).mul hB).trace)

def level (l : ℕ) (f : List (Arc n) → ℝ) : ℝ :=
  ∑ u : Fin l → Arc n, f (List.ofFn u)

theorem level_mono {f g : List (Arc n) → ℝ} (h : ∀ u, f u ≤ g u) (l : ℕ) :
    level l f ≤ level l g := sum_le_sum fun _ _ => h _

theorem level_nn {f : List (Arc n) → ℝ} (h : ∀ u, 0 ≤ f u) (l : ℕ) :
    0 ≤ level l f := sum_nonneg fun _ _ => h _

theorem level_le {f : List (Arc n) → ℝ} (h : ∀ u, 0 ≤ f u) (u : List (Arc n)) :
    f u ≤ level u.length f := by
  have w := single_le_sum (s := univ) (f := fun v : Fin u.length → Arc n => f (List.ofFn v))
    (fun _ _ => h _) (mem_univ u.get)
  simpa only [List.ofFn_get, level] using w

theorem level_sum (w : Arc n → ℝ) (B : Op m n) :
    HasSum (fun l => level l (wt w B)) (exp (gen m n w) * B).trace := by
  refine (trace_exp_sum (gen m n w) B).congr_fun fun l => ?_
  unfold gen level wt
  rw [ordered_pow, Finset.sum_mul, trace_sum, Finset.mul_sum]
  simp only [factor_chain, Matrix.smul_mul, trace_smul, smul_eq_mul, List.length_ofFn]

def bare (c : ℝ) (B : Op m n) (u : List (Arc n)) : ℝ := wt (fun _ => c) B u

theorem bare_nn {c : ℝ} (hc : 0 ≤ c) {B : Op m n} (hB : PositiveEntries B)
    (u : List (Arc n)) : 0 ≤ bare c B u := wt_nn (fun _ => hc) hB u

theorem bare_sum (J β : ℝ) (B : Op m n) :
    HasSum (fun l => level l (bare (β * J) B)) (heat m n J β * B).trace := by
  rw [heat_eq]
  exact level_sum _ _

theorem closed_sum (m n : ℕ) (J β : ℝ) :
    HasSum (fun l => level l (bare (β * J) (1 : Op m n))) (Z m n J β) := by
  simpa only [mul_one, Z] using bare_sum J β (1 : Op m n)

theorem wt_le_trace {w : Arc n → ℝ} (hw : ∀ a, 0 ≤ w a) {B : Op m n} (hB : PositiveEntries B)
    (u : List (Arc n)) : wt w B u ≤ (exp (gen m n w) * B).trace := by
  have g := level_sum w B
  exact (level_le (wt_nn hw hB) u).trans
    ((g.summable.le_tsum _ fun l _ => level_nn (wt_nn hw hB) l).trans_eq g.tsum_eq)

def wind (i : Bool) (u : List (Arc n)) : ℤ := (u.map (cross i)).sum

theorem wind_le (i : Bool) (u : List (Arc n)) : |wind i u| ≤ (u.length : ℤ) := by
  induction u with
  | nil => simp [wind]
  | cons a u h =>
    rw [show wind i (a :: u) = cross i a + wind i u from rfl, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_comm (u.length : ℤ)]
    exact (abs_add_le _ _).trans (add_le_add (cross_abs i a) h)

end QXY
