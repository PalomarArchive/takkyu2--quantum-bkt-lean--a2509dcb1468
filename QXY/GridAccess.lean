module

public import QXY.Shades
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two consequences of the same rare-site estimate for the normalized color law. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray QXY.Dipole Filter Topology

variable {n m ν d : ℕ} {p : Settings}

def Regular (p : Settings) (ν : ℕ) (E : Background m n) (d : ℕ) :=
  0 < ∑' z : Ray.Trial E d, process p ν E none z ∧
  Light (process (d:=d) p ν E none) (irregular p ν E)

variable {E : Background m n}

theorem payment_lower (h : Stable p ν) (hm : 2*ν ≤ m) (hr : Regular p ν E d)
    {P : Ray.Stream n} {b : ℝ} (T : Dipole.Trial P b) :
    1/2*reward b*(∑' z : Ray.Trial E d, process p ν E none z) ≤
      ∑ B, prize T B * reward b * (∑' z : Ray.Trial E d, shade p ν E none B z) := by
  have hc (B : Finset (Site n)) := shade_weight h hm E none B d
  have he := decompose_sum hc (shade_sum h hm E)
  have hpos : 0 < ∑ B, ∑' z : Ray.Trial E d, shade p ν E none B z := he.symm ▸ hr.1
  have hh := expected_prize T (palette_tame (process_weight p ν E none d) hc
    (shade_sum h hm E) hpos hr.2 hr.2 (shade_bad h hm E))
  change 1/2 ≤ (∑ B, (∑' z : Ray.Trial E d, shade p ν E none B z)*prize T B) /
    (∑ B, ∑' z : Ray.Trial E d, shade p ν E none B z) at hh
  rw [le_div_iff₀ hpos,he] at hh
  have hu := mul_le_mul_of_nonneg_right hh (reward_pos b).le
  rw [sum_mul] at hu
  refine le_trans (by ring : _ = _).le (hu.trans_eq ?_)
  exact sum_congr rfl fun _ _ => by ring

theorem grid_wind (h : Stable p ν) (hm : 2*ν ≤ m) (hr : Regular p ν E d) (i : Bool) :
    reward 8 * (∑' z : Ray.Trial E d, process p ν E none z) ≤
      6 * ∑' z : Ray.Trial E d, process p ν E none z * bit (nontrivialTurn E i z) := by
  have he := sum_le_sum (s:=univ) fun B _ => shade_wind h hm E i d B
  have hsum := decompose_sum (g:=fun B z => shade p ν E none B z * bit (nontrivialTurn E i z))
    (w:=fun z => process p ν E none z * bit (nontrivialTurn E i z))
    (fun B => (shade_weight h hm E none B d).mask (nontrivialTurn E i))
    (fun z => by rw [← sum_mul,shade_sum h hm])
  rw [← mul_sum,hsum] at he
  have hh := (payment_lower h hm hr (around n i)).trans he
  linarith

theorem grid_pair (h : Stable p ν) (hm : 2*ν ≤ m) (hr : Regular p ν E d) (x : Site n) :
    reward (lengthCost x) * (∑' z : Ray.Trial E d, process p ν E none z) ≤
      8 * ((∑' z : Ray.Trial E d, process p ν E (some (0,x)) z) +
        (∑' z : Ray.Trial E d, process p ν E (some (x,0)) z)) := by
  have he := sum_le_sum (s:=univ) fun B _ => shade_pair h hm E x d B
  rw [sum_add_distrib] at he
  have hh := (payment_lower h hm hr (route x).trial).trans he
  linarith [shade_total h hm E (some (0,x)) d,shade_total h hm E (some (x,0)) d]

def lightTurn (E : Background m n) (k : E.Index) (w : ℤ) := (w:ℝ) + E.offset k ≠ 0

theorem all_wind (h : Stable p ν) (hm : 2*ν ≤ m) (hr : ∀ᶠ d in atTop, Regular p ν E d)
    (i : Bool) :
    reward 8 * outcome ν (duration ν p.t) (standard n) (pureRate n) none E ≤
      6 * measured ν (duration ν p.t) (standard n) (pureRate n) none E i (lightTurn E) :=
  le_of_tendsto_of_tendsto ((joint_total p.positive.le (default_env n) ν none E).const_mul _)
    ((joint_limit p.positive.le (default_env n) ν none E i (lightTurn E)).const_mul _)
    (hr.mono fun _ hd => grid_wind h hm hd i)

theorem all_pair (h : Stable p ν) (hm : 2*ν ≤ m) (hr : ∀ᶠ d in atTop, Regular p ν E d)
    (x : Site n) :
    reward (lengthCost x) * outcome ν (duration ν p.t) (standard n) (pureRate n) none E ≤
      8 * (outcome ν (duration ν p.t) (standard n) (pureRate n) (some (0,x)) E +
        outcome ν (duration ν p.t) (standard n) (pureRate n) (some (x,0)) E) :=
  le_of_tendsto_of_tendsto ((joint_total p.positive.le (default_env n) ν none E).const_mul _)
    (((joint_total p.positive.le (default_env n) ν (some (0,x)) E).add
      (joint_total p.positive.le (default_env n) ν (some (x,0)) E)).const_mul _)
    (hr.mono fun _ hd => grid_pair h hm hd x)

end QXY.Bose
