module

public import QXY.BoseCount
public import QXY.GrandResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All parities, arbitrarily small positive inverse temperatures and the entire Fock trace. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace Filter Topology

variable {m n ν : ℕ} {β : ℝ}

theorem hot_green (h : ν ≤ m+1) (hb : 0 < β) (hh : Hot ν β) (x : Site n) :
    equalTime m ν β x ≤ 2 * β⁻¹ * (1/2:ℝ) ^ R x := by
  have hs := high_self m ν
  have ht := standard_sum hs hb.le (move_nn m 0 x)
  have he := count_paths h hb hh (test_move m 0 x hb) hs zero_le_one
    (follow (0:Site n) (R x)) (follow_length _) (fun _ _ => 0) (fun _ => flux_zero n)
    ht (by
      intro p hp
      have hn : (run m ν (room m ν) (standard n) (script p) * move m 0 x).trace ≠ 0 := by
        intro e
        simp [contribution,e] at hp
      obtain ⟨d,hd,he⟩ := codes_open x hn
      exact ⟨d,hd,he,by simp [fieldSum]⟩)
  rw [card_code,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [equalTime,div_le_iff₀ (partition_pos m n ν hb.le)]
  refine he.trans_eq ?_
  rw [mul_right_comm,← mul_pow,show (4:ℝ)*(1/8) = 1/2 by norm_num]
  ring

theorem hot_modulus (h : ν ≤ m+1) (hb : 0 < β) (hh : Hot ν β) (n : ℕ) (i : Bool) :
    stiffness m n ν β i ≤ 16 * (side n:ℝ)^2 * (1/2:ℝ)^side n := by
  let v (p : (Site n × Code (side n)) × Bool) := follow p.1.1 (side n) p.1.2
  have hs := high_self m ν
  have he := count_paths h hb hh (test_one m n hb.le) hs (by norm_num : (0:ℝ) ≤ 4)
    v (fun p => follow_length _ _) (fun p => uniformFlux i p.2) (fun _ => uniform_small ..)
    (momentZ_sum hs hb.le n i) (by
      intro p hp
      have h₁ : (run m ν (room m ν) (standard n) (script p)).trace ≠ 0 := by
        intro e
        simp [spiral,contribution,e] at hp
      have h₂ : wind i (arcs (script p)) ≠ 0 := by
        intro e
        simp [turns,hops,e] at hp
      obtain ⟨a,ha,he⟩ := codes_closed i h₁ h₂
      obtain ⟨b,hb'⟩ := field_select i (hops p) (closed_balanced h₁)
      refine ⟨(a,b),ha,he,?_⟩
      change _ ≤ 4 * (spiral m n ν (room m ν) β p * Real.exp (fieldSum (uniformFlux i b) (hops p)))
      rw [hb',mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sq_exp _) (spiral_nn hs hb.le p))
  rw [Fintype.card_prod,Fintype.card_prod,card_code,card_site,Fintype.card_bool] at he
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [stiffness,div_le_iff₀ (partition_pos m n ν hb.le)]
  refine he.trans_eq ?_
  rw [show (1/2:ℝ) = 4 * (1/8) by norm_num,mul_pow (4:ℝ)]
  ring

theorem hot_G (hb : 0 < β) (hh : Hot ν β) (x : Site n) :
    green ν β x ≤ 2 * β⁻¹ * (1/2:ℝ)^R x := by
  apply le_of_tendsto (green_limit ν hb x)
  filter_upwards [eventually_ge_atTop ν] with m hm
  exact hot_green (by omega) hb hh x

theorem hot_U (hb : 0 < β) (hh : Hot ν β) (n : ℕ) (i : Bool) :
    modulus n ν β i ≤ 16 * (side n:ℝ)^2 * (1/2:ℝ)^side n := by
  apply le_of_tendsto (modulus_limit n ν hb i)
  filter_upwards [eventually_ge_atTop ν] with m hm
  exact hot_modulus (by omega) hb hh n i

theorem modulus_nn (n ν : ℕ) (hb : 0 < β) (i : Bool) : 0 ≤ modulus n ν β i :=
  ge_of_tendsto (modulus_limit n ν hb i) (Eventually.of_forall fun m =>
    div_nonneg (momentZ_nn m n ν hb.le i) (partition_pos m n ν hb.le).le)

theorem hot_vanish (hb : 0 < β) (hh : Hot ν β) (i : Bool) :
    Tendsto (fun n => modulus n ν β i) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (geometric_zero (1/2) (by norm_num) (by norm_num) 16)
    (fun n => modulus_nn n ν hb i) (fun n => hot_U hb hh n i)

end QXY.Bose
