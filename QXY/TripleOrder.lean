module

public import QXY.Chronology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Symmetrizing a quadratic term over three clocks saves a factor of three in its upper bound. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray
variable {I : Type} {S T A B : Finset I} {i j k : I} {F : Mark.Field I}
variable {a b c x y z R D W : ℝ} {f g w : Finset I → ℝ}


def triple (F : Mark.Field I) (i j k : I) :=
  F.a i j*F.a i k + F.a j i*F.a j k + F.a k i*F.a k j

theorem triple_swap (F : Mark.Field I) (i j k : I) : triple F i j k = triple F j i k := by
  unfold triple; ring

theorem triple_end (F : Mark.Field I) (i j k : I) : triple F i j k = triple F i k j := by
  unfold triple; ring

def Ordered (F : Mark.Field I) (S : Finset I) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, triple F i j k ≤ F.h^2

theorem Ordered.sub (h : Ordered F S) (ht : T ⊆ S) : Ordered F T :=
  fun i hi j hj k hk => h i (ht hi) j (ht hj) k (ht hk)

theorem triple_repeat (F : Mark.Field I) (i j : I) : triple F i i j ≤ F.h^2 := by
  rw [triple,F.zero,zero_mul,zero_add,zero_add,← sq,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (F.abs ..) _

variable {e t : I → ℝ}
theorem Chronology.sorted (h : Chronology F S t e)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (h₁ : t i ≤ t j) (h₂ : t j ≤ t k) : triple F i j k ≤ F.h^2 := by
  rcases h₁.eq_or_lt with h₁|h₁
  · rw [h.ht hi hj h₁]
    exact triple_repeat ..
  rcases h₂.eq_or_lt with h₂|h₂
  · rw [h.ht hj hk h₂,triple_swap,triple_end]
    exact triple_repeat ..
  obtain ⟨ha,hb⟩ := h.early j hj i hi h₁
  obtain ⟨hc,hd⟩ := h.early k hk j hj h₂
  obtain ⟨he,hf⟩ := h.early k hk i hi (h₁.trans h₂)
  rw [triple,ha,hb,hc,hd,he,hf]
  rcases h.signs.all i hi with hi'|hi' <;> rcases h.signs.all j hj with hj'|hj' <;>
    rcases h.signs.all k hk with hk'|hk' <;> rw [hi',hj',hk'] <;> nlinarith [sq_nonneg F.h]

theorem Chronology.ordered (h : Chronology F S t e) : Ordered F S := by
  intro i hi j hj k hk
  have ha {i j k} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (h₁ : t i ≤ t j)
      (h₂ : t i ≤ t k) : triple F i j k ≤ F.h^2 := by
    rcases le_total (t j) (t k) with hh|hh
    · exact h.sorted hi hj hk h₁ hh
    rw [triple_end]; exact h.sorted hi hk hj h₂ hh
  rcases le_total (t i) (t j) with h₁|h₁
  · rcases le_total (t i) (t k) with h₂|h₂
    · exact ha hi hj hk h₁ h₂
    rw [triple_end,triple_swap]; exact h.sorted hk hi hj h₂ h₁
  rw [triple_swap]
  rcases le_total (t j) (t k) with h₂|h₂
  · exact ha hj hi hk h₁ h₂
  rw [triple_end,triple_swap]; exact h.sorted hk hj hi h₂ h₁

end QXY.Polar
