module

public import QXY.ExactScan
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Floor errors in the reflected moment sum. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

variable {l : List Node}

theorem valid_iff : valid l = true ↔ ∀ u ∈ l, radix ≤ u.1 ∧ u.1 ≤ radix*2000000000 := by
  simp [valid]

theorem radix_pos : 0 < (radix:ℝ) := by unfold radix; positivity

theorem node_pos {x : Node} (h : radix ≤ x.1) : 0 < (x.1:ℝ) :=
  radix_pos.trans_le (by exact_mod_cast h)

theorem resolution_pos : 0 < (resolution:ℝ) := by unfold resolution; positivity

def raw (j : ℕ) (x : Node) : ℝ :=
  (x.2:ℝ)*x.1^j + (x.2:ℝ)*radix^(2*j)/x.1^j

def moment (j : ℕ) (l : List Node) := (l.map (raw j)).sum

theorem div_round (a b : ℕ) (hb : 0 < (b:ℝ)) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  rw [le_div_iff₀ hb,div_le_iff₀ hb]
  have hp : 0 < b := by exact_mod_cast hb
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  exact_mod_cast (show a ≤ (a/b+1)*b by
    rw [Nat.add_mul,one_mul,Nat.mul_comm (a/b)]
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hp
    omega)

theorem tally_bounds (h : valid l = true) (j : ℕ) :
    ((tally j l:ℕ):ℝ) ≤ moment j l ∧ moment j l ≤ ((tally j l+l.length:ℕ):ℝ) := by
  induction l with
  | nil => simp [tally,moment]
  | cons x l ih =>
    have hh := valid_iff.mp h
    have hx := node_pos (hh x List.mem_cons_self).1
    obtain ⟨h₁,h₂⟩ := ih (valid_iff.mpr fun y hy => hh y (List.mem_cons_of_mem _ hy))
    obtain ⟨h₃,h₄⟩ := div_round (x.2*radix^(2*j)) (x.1^j) (by exact_mod_cast pow_pos hx j)
    rcases x with ⟨u,c⟩
    rw [tally,show moment j ((u,c)::l) = raw j (u,c) + moment j l by simp [moment],raw]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow] at h₂ h₃ h₄ ⊢
    constructor <;> linarith only [h₁,h₂,h₃,h₄]

end QXY.Rough
