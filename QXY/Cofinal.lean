module

public import QXY.StableBudget
public import QXY.StableRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterate to a defect-free winding shift in arbitrarily large even boxes. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n k : ℕ} {i : Scale}

theorem Stable.rewind (h : Stable k i) (hh : 4*modulus k i < side n)
    (hc : Course n (successor k i) (target (k+1) (successor k i))) :
    Course n i (target k i) := by
  refine course_step h.jump hh (by have := h.radius; omega)
    (b := 2*modulus k i) (by have := h.factor; omega) ?_
    (by unfold runWidth; omega) (by norm_num) (by have := h.large; omega)
    h.budget (by have := h.large; omega) h.extent (stable_energy h.large)
    (target_nn ..) h.rate hc
  change 2*modulus k i + 2*modulus k i ≤ 4*modulus k i + 1
  omega

theorem Stable.boxes (N : ℕ) (h : Stable k i) :
    ∃ n, N+2*i.r ≤ side n ∧ Even (side n) ∧ Course n i (target k i) := by
  induction N generalizing k i with
  | zero =>
    have ht := h.radius
    have hs : side (2*i.r-4) = 2*i.r := by unfold side; omega
    refine ⟨2*i.r-4,by omega,by rw [hs]; exact even_two_mul _,?_⟩
    apply last_stage payoff_pos.le payoff_le _ (h.upper.trans ((cap_limit k).trans
      (by norm_num))) prism_ends
    rw [hs,Nat.cast_mul,Nat.cast_ofNat]
    exact h.size
  | succ N ih =>
    obtain ⟨m,hm,he,hc⟩ := ih h.next
    change N + 2*(5*modulus k i) ≤ side m at hm
    have := h.radius
    have := h.factor
    exact ⟨m,by omega,he,h.rewind (by omega) hc⟩

theorem Course.lower {p q : ℝ} (hc : Course n i p) (hq : 0 ≤ q) (hqp : q ≤ p) :
    Course n i q := by
  obtain ⟨P,hP,h⟩ := hc
  exact ⟨P,⟨hP.1,fun A ha => hP.2 A (Tame_up ha hq hqp)⟩,h⟩

end QXY.Rough
