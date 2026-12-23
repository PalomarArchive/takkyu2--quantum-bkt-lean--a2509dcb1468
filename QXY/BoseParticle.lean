module

public import QXY.FockResponse
public import QXY.Particle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Single-particle witnesses give strict positivity at every positive temperature. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace Filter Topology QXY.Ray

variable {n m ν : ℕ} {β : ℝ}

theorem smallest_ladder (x : Site n) : create 0 x = raise 0 x := by
  ext σ τ
  rw [create,raise,Matrix.of_apply,Matrix.of_apply]
  split
  · rename_i h
    have hu : (τ x).val = 0 := by have := (σ x).isLt; omega
    simp [h.1,hu]
  rfl

theorem smallest_move (x y : Site n) : move 0 x y = pair 0 x y := by
  rw [move,smallest_ladder,smallest_ladder]; rfl

def walkPage (u : List (Arc n)) : Page n :=
  List.equivSigmaTuple (u.map Sum.inl)

theorem just_walk (u : List (Arc n)) :
    script (walkPage u) = u.map Sum.inl :=
  List.equivSigmaTuple.symm_apply_apply _

theorem recover_arcs (u : List (Arc n)) : hops (walkPage u) = u := by
  rw [hops,just_walk]
  induction u with
  | nil => rfl
  | cons e u ih => rw [List.map_cons,arcs_hop,ih]

theorem smallest_chain (ν : ℕ) (s : ℝ) (u : List (Arc n)) :
    run 0 ν s (standard n) (script (walkPage u)) = chain 0 u := by
  rw [just_walk]
  induction u with
  | nil => simp [run,chain_nil]
  | cons e u ih =>
    rw [chain_cons,List.map_cons,show run 0 ν s (standard n) (.inl e :: u.map Sum.inl) =
      move 0 (dst e) (src e) * run 0 ν s (standard n) (u.map Sum.inl) from rfl,
      ih,smallest_move]
    rfl

theorem prefactor_pos (hb : 0 < β) (n : ℕ) (s : ℝ) (l : ℕ) : 0 < prefactor n s β l := by
  unfold prefactor poisson; positivity

theorem first_num_pos (ν : ℕ) (hb : 0 < β) (x : Site n) : 0 < numerator 0 ν β x := by
  obtain ⟨u,hu⟩ := walk_pos 0 x
  have ht : 0 < (chain 0 u * pair 0 0 x).trace :=
    entry_trace_pos ((chain_nn 0 u).mul (pair_nn 0 0 x)) (particle 0 x)
      ((mul_pos hu (move_pos 0 0 x)).trans_le
        ((chain_nn 0 u).part (pair_nn 0 0 x) _ _ (particle 0 0)))
  have hs := high_self 0 ν
  have hh := standard_sum hs hb.le (move_nn 0 0 x)
  refine lt_of_lt_of_le ?_ ((hh.summable.le_tsum (walkPage u) (fun p _ =>
    contribution_nn hs hb.le (standard_slots _) (move_nn 0 0 x) p)).trans_eq hh.tsum_eq)
  rw [contribution,smallest_chain,smallest_move]
  exact mul_pos (prefactor_pos hb ..) ht

theorem first_moment_pos (n ν : ℕ) (hb : 0 < β) (i : Bool) : 0 < momentZ 0 n ν β i := by
  let u := route (0 : Site n) i (side n)
  have ht : 0 < (chain 0 u).trace := by
    apply entry_trace_pos (chain_nn _ _) (particle 0 0)
    simpa only [along_full,u] using along_pos 0 (0 : Site n) i (side n)
  have hs := high_self 0 ν
  have hh := momentZ_sum hs hb.le n i
  refine lt_of_lt_of_le ?_ ((hh.summable.le_tsum (walkPage u) (fun p _ =>
    mul_nonneg (spiral_nn hs hb.le p) (sq_nonneg _))).trans_eq hh.tsum_eq)
  rw [spiral,contribution,mul_one,smallest_chain,turns,recover_arcs,route_wind]
  simpa using mul_pos (prefactor_pos hb n (room 0 ν) (walkPage u).1) ht

theorem green_pos (ν : ℕ) (hb : 0 < β) (x : Site n) : 0 < green ν β x := by
  have ht : 0 < green ν β x * grand n ν β := (first_num_pos ν hb x).trans_le
    (ge_of_tendsto (numerator_limit ν hb x) (Eventually.of_forall fun m =>
      numerator_mono ν hb.le x (Nat.zero_le m)))
  exact pos_of_mul_pos_left ht (grand_pos n ν hb).le

theorem momentZ_mono (n ν : ℕ) (hb : 0 ≤ β) (i : Bool) :
    Monotone (fun m => momentZ m n ν β i) := by
  intro m k h
  have hs := high_self k ν
  exact hasSum_le (fun p => mul_le_mul_of_nonneg_right (spiral_le h hs hb p) (sq_nonneg _))
    (momentZ_sum (hs.drop h) hb n i) (momentZ_sum hs hb n i)

theorem modulus_pos (n ν : ℕ) (hb : 0 < β) (i : Bool) : 0 < modulus n ν β i := by
  have ht : 0 < modulus n ν β i * grand n ν β := (first_moment_pos n ν hb i).trans_le
    (ge_of_tendsto (moment_limit n ν hb i) (Eventually.of_forall fun m =>
      momentZ_mono n ν hb.le i (Nat.zero_le m)))
  exact pos_of_mul_pos_left ht (grand_pos n ν hb).le

end QXY.Bose
