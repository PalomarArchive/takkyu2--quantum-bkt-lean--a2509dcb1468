module

public import QXY.ClockLimit
public import QXY.Deflate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clock convergence and uniform mass bounds for tests growing exponentially with the word length. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Filter Topology

variable {I : Type} [Fintype I] {t M D : ℝ} {g : List I → ℝ} {d : ℕ}

structure Envelope (g : List I → ℝ) (M D : ℝ) : Prop where
  pos : 0 < D
  nn : ∀ l, 0 ≤ g l
  le : ∀ l, g l ≤ M * D ^ l.length

def deflate (g : List I → ℝ) (D : ℝ) (l : List I) := g l / D ^ l.length

theorem law_scale (t D : ℝ) (s : Schedule d I) :
    law (t*D) s = law t s * D ^ (reading s).length := by
  rw [reading_length,volumeOf,← prod_pow_eq_pow_sum,law,law,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [clock,clock,poisson,poisson,mul_pow]
  ring

theorem Envelope.eq (h : Envelope g M D) (t : ℝ) (s : Schedule d I) :
    law (t*D) s * deflate g D (reading s) = law t s * g (reading s) := by
  rw [deflate,law_scale,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ h.pos.ne')]

theorem Envelope.weight (h : Envelope g M D) (ht : 0 ≤ t) (d : ℕ) :
    Weight (fun s : Schedule d I => law t s * g (reading s)) := by
  have hp := h.pos
  simp_rw [← h.eq]
  exact (law_weight (mul_nonneg ht hp.le) _).test
    (fun _ => div_nonneg (h.nn _) (by positivity))
    (fun _ => (div_le_iff₀ (by positivity)).mpr (h.le _))

def reserveMass (t M D : ℝ) (I : Type) [Fintype I] := M * Real.exp (t*D) ^ Fintype.card I

theorem Envelope.bound (h : Envelope g M D) (ht : 0 ≤ t) (d : ℕ) :
    output t g d ≤ reserveMass t M D I := by
  have hh := series_product (I:=I) (D:=fun _ => Slot d) (w:=fun _ => clock (t*D))
    (fun _ => clock_total (mul_nonneg ht h.pos.le) d)
    (fun _ => clock_nn (mul_nonneg ht h.pos.le))
  rw [prod_const,card_univ] at hh
  refine hasSum_le (fun s => ?_) (h.weight ht d).sum.hasSum (hh.mul_left M)
  change law t s * g (reading s) ≤ M * law (t*D) s
  rw [law_scale,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.le _) ((law_weight ht _).nn _)

theorem Envelope.limit [DecidableEq I] (h : Envelope g M D) (ht : 0 ≤ t) :
    Tendsto (output t g) atTop (𝓝 (∑' l, wordLevel t g l)) := by
  have hp := h.pos
  have he : output t g = output (t*D) (deflate g D) := by
    funext d
    simp only [output,h.eq]
  have hw (l : ℕ) : wordLevel t g l = wordLevel (t*D) (deflate g D) l := by
    rw [wordLevel,wordLevel,mul_sum,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [poisson,poisson,mul_pow,deflate,List.length_ofFn]
    field_simp
  simp_rw [he,hw]
  exact clock_limit (mul_nonneg ht hp.le)
    (fun _ => div_nonneg (h.nn _) (by positivity))
    (fun _ => (div_le_iff₀ (by positivity)).mpr (h.le _))

end QXY.Bose
