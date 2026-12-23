module

public import QXY.Burden
public import QXY.Amplitude
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Directed hopping rates and their real symmetric part. Only eight arcs touch a site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Ray

variable {m n : ℕ} {w : Arc n → ℝ} {a : ℝ}

def jumpOp (m : ℕ) (e : Arc n) := move m (dst e) (src e)

@[simp] theorem jump_t (m : ℕ) (e : Arc n) : (jumpOp m e)ᵀ = jumpOp m (rev e) := by
  simp [jumpOp]

def traffic (m : ℕ) (w : Arc n → ℝ) := ∑ e, w e • jumpOp m e

theorem traffic_t (m : ℕ) (w : Arc n → ℝ) :
    (traffic m w)ᵀ = traffic m (fun e => w (rev e)) := by
  rw [traffic,traffic,transpose_sum,← sum_rev (fun e => w (rev e) • jumpOp m e)]
  simp only [transpose_smul,jump_t,rev_rev]

theorem traffic_pos (m : ℕ) (h : ∀ e, 0 ≤ w e) : PositiveEntries (traffic m w) :=
  PositiveEntries.sum fun e _ => (move_nn _ _ _).smul (h e)

def partTraffic (m : ℕ) (w : Arc n → ℝ) (S : Finset (Arc n)) :=
  ∑ e ∈ S, w e • bridgeHop m (dst e) (src e)

theorem part_pos (m : ℕ) (h : ∀ e, 0 ≤ w e) (S : Finset (Arc n)) :
    PositiveEntries (partTraffic m w S) :=
  PositiveEntries.sum fun e _ => (bridge_pos m _ _).smul (h e)

theorem part_symm (m : ℕ) (w : Arc n → ℝ) (S : Finset (Arc n)) :
    (partTraffic m w S).IsSymm := by
  rw [IsSymm,partTraffic,transpose_sum]
  exact sum_congr rfl fun e _ => ((bridge_symm m _ _).smul _).eq

theorem symm_traffic (m : ℕ) (w : Arc n → ℝ) :
    symmPart (traffic m w) = partTraffic m w univ := by
  rw [symmPart,traffic,partTraffic,transpose_sum,Finset.smul_sum,Finset.smul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [transpose_smul,bridgeHop,symmPart,jumpOp]; module

theorem traffic_motion (m : ℕ) (ha : 0 ≤ a) (h : ∀ e, 0 ≤ w e) (hh : ∀ e, w e ≤ a) :
    Motion (symmPart (traffic m w)) (8*a) := by
  rw [symm_traffic]
  refine ⟨part_pos m h _,part_symm ..,fun x =>
    ⟨partTraffic m w (near x)ᶜ,partTraffic m w (near x),?_,?_,part_symm ..,
      part_pos m h _,part_pos m h _,?_⟩⟩
  · exact (sum_compl_add_sum _ _).symm
  · apply Submodule.sum_mem
    intro e he
    have hs : src e ≠ x := fun ht => (mem_compl.mp he) (mem_near.mpr (.inl ht.symm))
    have hd : dst e ≠ x := fun ht => (mem_compl.mp he) (mem_near.mpr (.inr ht.symm))
    rw [bridge_eq]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (move_supported m hd hs))
      (Submodule.smul_mem _ _ (move_supported m hs hd)))
  intro A t hs hp ht
  rw [partTraffic,map_sum]
  refine le_trans (b := ∑ _ ∈ near x, a*t) (sum_le_sum fun e _ => ?_) ?_
  · rw [map_smul,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (bridge_off hs hp ht _ _) (h e)).trans
      (mul_le_mul_of_nonneg_right (hh e) (ht.nonneg hp))
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast near_card x) ha) (ht.nonneg hp)

theorem traffic_const (m n : ℕ) (b : ℝ) :
    (traffic m (fun _ : Arc n => b)).IsSymm := traffic_t ..

end QXY.Bose
