module

public import QXY.HopPhase
public import QXY.TripleOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The midpoint tie convention makes the three-clock estimate valid even before restricting to distinct times. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {m n : ℕ} {x : Site n} {σ τ : State m n} {i j k : Moment n}

theorem same_clock (h : i.1 = j.1) : (Mark.phase σ τ x).a i j = 0 := by
  simp only [Mark.phase,advance,h]
  norm_num [bit]

theorem triple_tie (k : Moment n) (h : i.1 = j.1) :
    triple (Mark.phase σ τ x) i j k ≤ (Mark.phase σ τ x).h^2 := by
  let F := Mark.phase σ τ x
  rw [triple,same_clock h,same_clock h.symm,zero_mul,zero_mul,zero_add,zero_add]
  exact le_trans (le_abs_self _) (by
    rw [abs_mul,sq]
    exact mul_le_mul (F.abs ..) (F.abs ..) (abs_nonneg _) F.nn)

theorem before_pair (σ τ : State m n) (x : Site n) (h : i.1 < j.1) :
    (Mark.phase σ τ x).a i j = -(Mark.phase σ τ x).h*jump x j.2 ∧
    (Mark.phase σ τ x).a j i = (Mark.phase σ τ x).h*jump x i.2 := by
  simp only [Mark.phase,advance,bit_false h.ne,bit_false h.ne',bit_false h.not_gt,bit_true h]
  have hp := cap_pos m
  constructor <;> field_simp <;> ring

theorem signs_three {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    b*c - a*c + a*b ≤ 1 := by
  rw [abs_le] at ha hb hc
  linarith only [mul_nonneg (mul_nonneg (show 0 ≤ 1+a by linarith)
    (show 0 ≤ 1-b by linarith)) (show 0 ≤ 1+c by linarith),
    mul_nonneg (mul_nonneg (show 0 ≤ 1-a by linarith)
    (show 0 ≤ 1+b by linarith)) (show 0 ≤ 1-c by linarith)]

theorem sorted_phase (h : i.1 ≤ j.1) (h' : j.1 ≤ k.1) :
    triple (Mark.phase σ τ x) i j k ≤ (Mark.phase σ τ x).h^2 := by
  rcases h.eq_or_lt with h|h
  · exact triple_tie _ h
  rcases h'.eq_or_lt with h'|h'
  · rw [triple_swap,triple_end]
    exact triple_tie _ h'
  obtain ⟨h₁,h₂⟩ := before_pair σ τ x h
  obtain ⟨h₃,h₄⟩ := before_pair σ τ x h'
  obtain ⟨h₅,h₆⟩ := before_pair σ τ x (h.trans h')
  rw [triple,h₁,h₂,h₃,h₄,h₅,h₆]
  linarith only [mul_le_mul_of_nonneg_left (signs_three
    (jump_le x i.2) (jump_le x j.2) (jump_le x k.2)) (sq_nonneg (Mark.phase σ τ x).h)]

theorem phase_ordered (σ τ : State m n) (x : Site n) (V : Finset (Moment n)) :
    Ordered (Mark.phase σ τ x) V := by
  intro i _ j _ k _
  have ha {i j k : Moment n} (h₁ : i.1 ≤ j.1) (h₂ : i.1 ≤ k.1) :
      triple (Mark.phase σ τ x) i j k ≤ (Mark.phase σ τ x).h^2 := by
    rcases le_total j.1 k.1 with hh|hh
    · exact sorted_phase h₁ hh
    rw [triple_end]; exact sorted_phase h₂ hh
  rcases le_total i.1 j.1 with h₁|h₁
  · rcases le_total i.1 k.1 with h₂|h₂
    · exact ha h₁ h₂
    rw [triple_end,triple_swap]
    exact sorted_phase h₂ h₁
  rw [triple_swap]
  rcases le_total j.1 k.1 with h₂|h₂
  · exact ha h₁ h₂
  rw [triple_end,triple_swap]
  exact sorted_phase h₂ h₁

end QXY.Polar
