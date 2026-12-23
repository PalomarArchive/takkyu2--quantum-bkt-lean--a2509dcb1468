module

public import QXY.Propagate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Stiffness forces an inverse-square lower bound on every admissible shell. -/

@[expose] public section
noncomputable section

open Classical

namespace QXY

variable {m n k : ℕ} {J β : ℝ}

theorem crosses (hk : k+1 ≤ across n) :
    ∃ j : ℕ, 1 ≤ j ∧ j*(k+1) ≤ across n ∧ side n ≤ 4*(j+1)*(k+1) := by
  let j := across n / (k+1)
  have he : across n < (j+1)*(k+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mp (Nat.lt_succ_self _)
  refine ⟨j,(Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr (by simpa using hk),
    Nat.div_mul_le_self _ _,?_⟩
  rw [mul_assoc]
  unfold across at he
  unfold side at he ⊢
  omega

theorem shell_hit (hc : 0 ≤ β*J) (hu : 2/25 ≤ U m n J β false) (hk : k+1 ≤ across n) :
    ∃ x : Site n, k ≤ R x ∧ R x ≤ k+1 ∧
      shellPrefactor (shellCost m (β*J)) / (k+1:ℝ)^2 < equalCorr m (β*J) 0 x := by
  by_contra! hh
  obtain ⟨j,hj,hja,hL⟩ := crosses hk
  obtain ⟨M,hM,hf,he⟩ := iter_bound hc (m := m) (k := k) (n := n) hh hj
  have hF : Far m n (β*J) (across n) M := fun x hx => hf x (hja.trans hx)
  have ht : (side n:ℝ) ≤ 4*((j:ℝ)+1)*(k+1:ℝ) := by exact_mod_cast hL
  have hq := shell_pos m (β*J)
  have hw : β*J*timeCost m (β*J) * side n * M ≤
      shellCost m (β*J) * (4*((j:ℝ)+1)*(k+1:ℝ)) * M := by
    gcongr
    exact shell_current_ge ..
  linarith only [far_floor hc hu hM hF,he,hw]

theorem oriented_hit (hc : 0 ≤ β*J) (hu : 2/25 ≤ U m n J β false) (hk : k+1 ≤ across n) :
    ∃ r : ℕ, k ≤ r ∧ r ≤ k+1 ∧ ∃ y : Coord n,
      shellPrefactor (shellCost m (β*J)) / (k+1:ℝ)^2 < equalCorr m (β*J) 0 (r,y) := by
  obtain ⟨⟨x,y⟩,h₁,h₂,h₃⟩ := shell_hit hc hu hk
  let P := shellPrefactor (shellCost m (β*J)) / (k+1:ℝ)^2
  have hv (s t : Coord n) (h : P < equalCorr m (β*J) 0 (s,t)) :
      ∃ z : Coord n, P < equalCorr m (β*J) 0 ((rad s : Coord n),z) := by
    rcases rad_repr s with hs|hs
    · refine ⟨t,?_⟩
      exact h.trans_eq (congrArg (fun u => equalCorr m (β*J) 0 (u,t)) hs)
    refine ⟨-t,?_⟩
    rw [← equal_neg]
    simpa only [Prod.neg_mk,neg_neg,← hs] using h
  refine ⟨R (x,y),h₁,h₂,?_⟩
  rcases le_total (rad x) (rad y) with he|he
  · rw [show R (x,y) = rad y from max_eq_right he]
    exact hv y x (h₃.trans_eq (equal_swap _ _ _))
  rw [show R (x,y) = rad x from max_eq_left he]
  exact hv x y h₃

end QXY
