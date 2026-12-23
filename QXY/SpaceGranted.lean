module

public import QXY.WordLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Retaining a complete clear pair in the stable region. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

theorem Stable.clear_bound (h : Stable σ τ x (book s)) (ha : hit x a) :
    (cleared s a:ℝ) ≤ space σ τ x s := by
  have ht (b : Bool) : (unlit x b s:ℝ)+4*cleared s a ≤ available σ τ x := by
    have he := h.2.2.1 b a ha
    simp only [directed,frequency_eq] at he
    change (through x b s:ℝ)+4*nAt s a ≤ _ at he
    apply le_trans _ he
    exact add_le_add (by exact_mod_cast dark_le x b s)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast index_le s a clear) (by norm_num))
  have hv := ht true
  have hw := ht false
  unfold available at hv hw
  rw [space,Nat.cast_max]
  rcases le_total (unlit x true s:ℝ) (unlit x false s) with he|he
  · rw [max_eq_right he]; linarith
  rw [max_eq_left he]; linarith

theorem Stable.load_bound (h : Stable σ τ x (book s)) (ha : a ∈ half x true) :
    loadAt s a ≤ allowance σ τ x s := by
  have he := h.2.2.2 a (Or.inl (mem_filter.mp ha).2)
  rw [localCount_eq,frequency_eq,frequency_eq,← count_dark] at he
  have hh := single_le_sum (f:=loadAt s) (fun _ _ => Nat.zero_le _) ha
  have hv : loadAt s a ≤ nAt s a + nAt s (rev a) :=
    Nat.add_le_add (index_le s a clear) (index_le s (rev a) clear)
  unfold allowance
  omega

theorem Stable.accept (h : Stable σ τ x (book s)) (ha : a ∈ half x true) :
    (cardAt σ τ s (src a)).accept (groupSlots n d (tone s clear) a.1) = 1 := by
  have he : x = src a := (mem_filter.mp ha).2
  rw [← he]
  apply Endpoint.accept_all
  · have h₁ := h.clear_bound (Or.inl he)
    have h₂ := h.clear_bound (show hit x (rev a) from Or.inr (by simpa using he))
    rcases a with ⟨e,b⟩
    cases b
    · exact ⟨h₁,h₂⟩
    exact ⟨h₂,h₁⟩
  rw [pair_clear]
  exact h.load_bound ha

end QXY.Weave
