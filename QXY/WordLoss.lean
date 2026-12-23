module

public import QXY.ShareSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local tests which use only the physical word and the two boundary configurations. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}
variable {w : List (Arc n)} {c : ℝ}

def available (σ τ : State m n) (x : Site n) :=
  95/100*cap m-1/2-reach σ τ x

def Stable (σ τ : State m n) (x : Site n) (w : List (Arc n)) :=
  Interior σ τ x ∧
  (∀ b, (directed x b w:ℝ)+64 ≤ available σ τ x) ∧
  (∀ b a, hit x a → (directed x b w:ℝ)+4*Ray.frequency a w ≤ available σ τ x) ∧
  (∀ a, hit x a → localCount x w + 3*(Ray.frequency a w + Ray.frequency (rev a) w)
    ≤ (program σ τ x).long)

def charge (k : ℕ) := (1/10^13:ℝ)*(16/5:ℝ)^k
def fees (x : Site n) (w : List (Arc n)) :=
  (4/50000000:ℝ) + ∑ a ∈ near x, charge (Ray.frequency a w)

def deficit (σ τ : State m n) (x : Site n) (w : List (Arc n)) :=
  (program σ τ x).fee (localCount x w) + fees x w

theorem fees_nn (x : Site n) (w : List (Arc n)) : 0 ≤ fees x w :=
  add_nonneg (by norm_num) (sum_nonneg fun _ _ => by unfold charge; positivity)

theorem deficit_nn (σ τ : State m n) (x : Site n) (w : List (Arc n)) : 0 ≤ deficit σ τ x w :=
  add_nonneg (Real.exp_pos _).le (fees_nn ..)

def cost (m n : ℕ) : Loss m n where
  value σ τ w x := if Stable σ τ x w then min 1 (deficit σ τ x w) else 1
  nn _ _ _ _ := by
    split
    · exact le_min zero_le_one (deficit_nn ..)
    exact zero_le_one
  le _ _ _ _ := by split; exact min_le_left ..; exact le_rfl

theorem stable_open (h : Stable σ τ x (book s))
    (hu : deficit σ τ x (book s) < 1) : openSite σ τ x s := by
  unfold deficit at hu
  have hf := (le_add_of_nonneg_right (fees_nn x (book s))).trans_lt hu
  rw [localCount_eq] at hf
  have hh (b : Bool) : (unlit x b s:ℝ) + 64 ≤ available σ τ x := by
    have he := h.2.1 b
    simp only [directed,frequency_eq] at he
    change (through x b s:ℝ)+64 ≤ _ at he
    exact (add_le_add (show (unlit x b s:ℝ) ≤ through x b s by exact_mod_cast dark_le x b s) le_rfl).trans he
  refine ⟨(dark_le_near x s).trans ((trust σ τ x).toCertified.short_enough hf),?_⟩
  rw [space,Nat.cast_max]
  have ht := hh true
  have hv := hh false
  unfold available at *
  rcases le_total (unlit x true s:ℝ) (unlit x false s) with he|he
  · rw [max_eq_right he]; linarith
  rw [max_eq_left he]; linarith

end QXY.Weave
