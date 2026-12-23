module

public import QXY.FlightLaw
public import QXY.RescaleClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common exponential bound for all endpoint pairs and all indicator tests. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray Matrix

variable {m n ν d : ℕ} {u : Site n → ℝ} {w : Arc n → ℝ} {t : ℝ} {q : Shot n}

def paidLetter (m ν : ℕ) (u : Site n → ℝ) (w : Arc n → ℝ) (a : Glyph n) :=
  (liftRate w a * (ν:ℝ)⁻¹) • letter m ν (room m ν) u a

theorem paid_nn (hu : Environment u w) (m ν : ℕ) (a : Glyph n) :
    PositiveEntries (paidLetter m ν u w a) := by
  have hh : 0 ≤ liftRate w a := by
    rcases a with a|x
    · exact hu.2.2 a
    exact zero_le_one
  exact (letter_nn (high_self _ _) hu.1 a).smul (mul_nonneg hh (by positivity))

theorem draw_cons (ν : ℕ) (t : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ)
    (q : Shot n) (σ τ : State m n) (a : Glyph n) (l : List (Glyph n)) :
    draw ν t u w q σ τ (a::l) =
      ∑ b, paidLetter m ν u w a σ b * draw ν t u w q b τ l := by
  have ha : factor w (arcs (a::l)) = liftRate w a * factor w (arcs l) := by
    cases a <;> simp [factor,liftRate]
  simp only [draw,layer,paidLetter,ha,List.length_cons,run,List.map_cons,List.prod_cons,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  simp only [mul_sum,pow_succ]
  refine sum_congr rfl fun b _ => ?_
  ring

def maxStart (m ν : ℕ) (t : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n) :=
  ∑ σ : State m n, ∑ τ, draw ν t u w q σ τ []

def maxLetter (m ν : ℕ) (u : Site n → ℝ) (w : Arc n → ℝ) :=
  1 + ∑ a, ∑ σ : State m n, ∑ τ, paidLetter m ν u w a σ τ

theorem draw_bound (hu : Environment u w) (ν : ℕ) (t : ℝ) (q : Shot n)
    (σ τ : State m n) (l : List (Glyph n)) :
    draw ν t u w q σ τ l ≤ maxStart m ν t u w q * maxLetter m ν u w ^ l.length := by
  induction l generalizing σ with
  | nil =>
    rw [List.length_nil,pow_zero,mul_one]
    exact (single_le_sum (f:=fun b => draw ν t u w q σ b []) (fun _ _ => draw_nn hu ..)
      (mem_univ τ)).trans (single_le_sum
        (f:=fun a : State m n => ∑ b, draw ν t u w q a b [])
        (fun _ _ => sum_nonneg (fun _ _ => draw_nn hu ..)) (mem_univ σ))
  | cons a l ih =>
    rw [draw_cons,List.length_cons,pow_succ,← mul_assoc,mul_comm _ (maxLetter ..)]
    let M := maxStart m ν t u w q * maxLetter m ν u w ^ l.length
    have hh : 0 ≤ M := (draw_nn hu _ _ _ σ τ l).trans (ih σ)
    have hb : ∑ b, paidLetter m ν u w a σ b ≤ maxLetter m ν u w := by
      unfold maxLetter
      refine le_add_of_nonneg_of_le zero_le_one ?_
      refine le_trans ?_ (single_le_sum (f:=fun i => ∑ b, ∑ c, paidLetter m ν u w i b c)
        (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg
        (fun _ _ => paid_nn hu ..))) (mem_univ a))
      exact single_le_sum (f:=fun b => ∑ c, paidLetter m ν u w a b c)
        (fun _ _ => sum_nonneg (fun _ _ => paid_nn hu ..)) (mem_univ σ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hh)
    rw [sum_mul]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih b) (paid_nn hu ..)

def readTest (ν : ℕ) (t : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ)
    (q : Shot n) (σ τ : State m n) (F : List (Arc n) → Prop) (v : List (Glyph n)) :=
  draw ν t u w q σ τ v * bit (F (arcs v))

theorem draw_envelope (hu : Environment u w) (ν : ℕ) (t : ℝ) (q : Shot n)
    (σ τ : State m n) (F : List (Arc n) → Prop) :
    Envelope (readTest ν t u w q σ τ F) (maxStart m ν t u w q) (maxLetter m ν u w) :=
  ⟨add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => paid_nn hu ..),
    fun _ => mul_nonneg (draw_nn hu ..) (bit_nn _),
    fun _ => (mul_le_of_le_one_right (draw_nn hu ..) (bit_le _)).trans (draw_bound hu ..)⟩

end QXY.Bose
