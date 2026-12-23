module

public import QXY.MarkGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Endpoint factors for retaining the Gaussian current separately on each clean bond. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse
variable {m n d : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}

variable {s t : Frame n d}

def guarded (σ τ : State m n) (x : Site n) (s : Frame n d) := ∀ b, (unlit x b s:ℝ) ≤ slack σ τ x

def licence (x : Site n) (r : Script n d) (a : Arc n) :=
  if hit x a then Real.sqrt (bid r a) else 1

def quota (σ τ : State m n) (x : Site n) (s : Frame n d) :=
  bit (guarded σ τ x s) * ∏ a, licence x (tone s clear) a

theorem licence_nn (x : Site n) (r : Script n d) (a : Arc n) : 0 ≤ licence x r a := by
  unfold licence; split <;> positivity

theorem licence_le (x : Site n) (r : Script n d) (a : Arc n) : licence x r a ≤ 1 := by
  unfold licence
  split
  · exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using bid_le r a⟩
  exact le_rfl

theorem quota_nn (σ τ : State m n) (x : Site n) (s : Frame n d) : 0 ≤ quota σ τ x s :=
  mul_nonneg (bit_nn _) (prod_nonneg fun _ _ => licence_nn ..)

theorem quota_le (σ τ : State m n) (x : Site n) (s : Frame n d) : quota σ τ x s ≤ 1 :=
  (mul_le_of_le_one_left (prod_nonneg fun _ _ => licence_nn ..) (bit_le _)).trans
    (prod_le_one₀ (fun _ _ => licence_nn ..) fun _ _ => licence_le ..)

theorem pass_count (h : quota σ τ x s ≠ 0) (a : Arc n) (ha : hit x a) :
    bid (tone s clear) a ≠ 0 := by
  intro he
  have hz : licence x (tone s clear) a = 0 := by
    rw [licence,ite_eq_left ha,he,Real.sqrt_zero]
  exact h (by rw [quota,prod_eq_zero (mem_univ _) hz,mul_zero])

theorem easy_quota (h : easy x s) (hl : ∀ b, (through x b s:ℝ) ≤ slack σ τ x) : 1-budget/2 ≤ quota σ τ x s := by
  have hf (k : Tint) : Few 42 x (tone s k) :=
    fun a ha => (index_le s a k).trans (h a ha)
  have hg : guarded σ τ x s := fun b => le_trans (by exact_mod_cast dark_le x b s) (hl b)
  have hs : 1-budget/2 ≤ qualityFloor^(near x).card := by
    unfold qualityFloor budget
    rw [show (1:ℝ)-1/2500000000 = 1+ -(1/2500000000) by norm_num]
    refine le_trans ?_ (one_add_mul_le_pow (by norm_num) _)
    have hh : ((near x).card:ℝ) ≤ 8 := by exact_mod_cast near_card x
    linarith
  rw [quota,bit_true hg,one_mul,← prod_subset (subset_univ (near x))
    (fun a _ ha => by rw [licence,ite_eq_right (mt mem_near.mpr ha)])]
  rw [← prod_const] at hs
  refine hs.trans (prod_le_prod₀ (fun _ _ => qualityFloor_bounds.1) fun a ha => ?_)
  have hh := mem_near.mp ha
  rw [licence,ite_eq_left hh]
  exact Real.le_sqrt_of_sq_le ((by rw [sq]; exact mul_le_of_le_one_right qualityFloor_bounds.1 qualityFloor_bounds.2 : qualityFloor^2 ≤ qualityFloor).trans
    (bid_high (hf clear) hh))

end QXY.Mark
