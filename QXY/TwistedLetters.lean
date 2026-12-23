module

public import QXY.Growth
public import QXY.Fourier
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Microscopic twist through the seam, including the scalar part of each diagonal event. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Ray
open scoped Matrix.Norms.Operator

variable {n m ν : ℕ} {s β : ℝ}

def wound (m ν : ℕ) (s : ℝ) (i : Bool) (θ : ℝ) : Glyph n → COp m n
  | .inl e => phase θ (cross i e) • complexify (jumpOp m e)
  | .inr x => complexify (letter m ν s (standard n) (.inr x))

theorem wound_chain (m ν : ℕ) (s : ℝ) (i : Bool) (θ : ℝ) (v : List (Glyph n)) :
    (v.map (wound m ν s i θ)).prod =
      phase θ (wind i (arcs v)) • complexify (run m ν s (standard n) v) := by
  induction v with
  | nil => simp [run,wind,phase]
  | cons a v ih =>
    have he : run m ν s (standard n) (a::v) =
        letter m ν s (standard n) a * run m ν s (standard n) v := rfl
    rw [List.map_cons,List.prod_cons,ih,he,map_mul]
    rcases a with e|x
    · rw [wound,Matrix.smul_mul,Matrix.mul_smul,smul_smul,arcs_hop,
        show wind i (e :: arcs v) = cross i e + wind i (arcs v) from rfl,phase_add]
      rfl
    rw [Matrix.mul_smul,wound,arcs_site]

theorem wound_sum (m n ν : ℕ) (s : ℝ) (i : Bool) (θ : ℝ) :
    ∑ a : Glyph n, wound m ν s i θ a =
      -threaded m n ν i θ + (shift n s:ℂ) • (1 : COp m n) := by
  have he : threaded m n ν i θ = complexify (∑ x : Site n, well m ν x) -
      ∑ e : Arc n, phase θ (cross i e) • complexify (jumpOp m e) := rfl
  rw [Fintype.sum_sum_type,he]
  simp only [wound,letter,standard,one_smul,← map_sum,sum_sub_distrib,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ,shift,map_sub,complexify_smul,map_one,
    Complex.ofReal_mul,Complex.ofReal_natCast,smul_smul]
  abel

theorem wound_exp (m n ν : ℕ) (s β : ℝ) (i : Bool) (θ : ℝ) :
    exp ((-(β:ℂ)) • threaded m n ν i θ) =
      (Real.exp (-(β*shift n s)):ℂ) • exp ((β:ℂ) • ∑ a : Glyph n, wound m ν s i θ a) := by
  rw [wound_sum,smul_add,smul_smul,smul_neg,← neg_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_scalar_c,Matrix.mul_smul,mul_one,smul_smul,Complex.ofReal_exp,← Complex.ofReal_mul,
    ← Complex.exp_add,Complex.ofReal_neg,neg_add_cancel,Complex.exp_zero,one_smul]

def turns (i : Bool) (p : Page n) : ℝ := wind i (hops p)

theorem angle_levels (m n ν : ℕ) (s β : ℝ) (i : Bool) (θ : ℝ) :
    HasSum (fun l => ∑ v : Fin l → Glyph n,
      spiral m n ν s β ⟨l,v⟩ * Real.cos (θ*turns i ⟨l,v⟩)) (angle m n ν β i θ) := by
  rw [angle,wound_exp m n ν s,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  have h := Complex.reCLM.hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) ((β:ℂ) • ∑ a : Glyph n, wound m ν s i θ a)).matrix_trace
  refine (h.mul_left _).congr_fun fun l => ?_
  change _ = _ * (((l.factorial:ℝ)⁻¹ • ((β:ℂ) • ∑ a : Glyph n, wound m ν s i θ a)^l).trace).re
  rw [trace_smul,Complex.smul_re,smul_eq_mul,smul_pow,ordered_pow,Finset.smul_sum,trace_sum,
    Complex.re_sum,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [wound_chain,trace_smul,trace_smul,complexify_trace,smul_eq_mul,smul_eq_mul,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,phase_re]
  simp only [spiral,contribution,mul_one,script,turns,hops,prefactor,poisson]
  ring

end QXY.Bose
