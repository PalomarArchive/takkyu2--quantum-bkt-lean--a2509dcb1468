module

public import QXY.Constraint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A discrete winding estimate on a graph with arbitrary prescribed sources and blocked bonds. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

structure Channels (n : ℕ) where
  B : Finset (Site n)
  t : Bond n → ℝ
  ε : ℝ
  wide : ∀ e, Wide (t e) ε

theorem soft_zero : Soft (fun _ => 0) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv he
  simp only [smul_eq_mul,zero_add]
  have hg := mul_nonneg (mul_nonneg (mul_nonneg soft_pos.le hu) hv) (sq_nonneg (x-y))
  have hh : v = 1-u := by linarith
  rw [hh] at hg ⊢
  linarith

theorem point_weight {I : Type} (a : I) : Weight (fun i => bit (i = a)) :=
  ⟨fun _ => bit_nn _, ((hasSum_ite_eq a (1:ℝ)).congr_fun
    (g := fun i => bit (i = a)) fun i => by by_cases h : i = a <;> simp [bit,h]).summable⟩

variable {n : ℕ} (C : Channels n)

def channel (e : Bond n) (j : ℤ) : ℝ :=
  if Clear C.B e then difference (onInt (damp (C.t e) C.ε)) j else bit (j = 0)

theorem channel_weight (e : Bond n) : Weight (channel C e) := by
  have h := damp_law (C.wide e).pos (C.wide e).nn
  unfold channel
  by_cases he : Clear C.B e
  · simp only [he,ite_true]
    exact ⟨fun j => (h.difference_pos j).le,h.diff_summable⟩
  simp only [he,ite_false]
  exact point_weight _

def corridor (b : ℝ) : Medium n where
  shift := b
  pot e := if Clear C.B e then potential (C.t e) C.ε else fun _ => 0
  soft e := by
    split
    · exact (C.wide e).soft
    exact soft_zero

def transport (D : Site n → ℝ) (z : Current n) :=
  (∏ e, channel C e (z e)) * bit (Charges D (realFlow z))

theorem transport_weight (D : Site n → ℝ) : Weight (transport C D) :=
  (weight_product (D := fun _ => ℤ) (w := channel C) (channel_weight C)).mask _

theorem corridor_eq (b : ℝ) (D : Site n → ℝ) (z : Current n) :
    (corridor C b).w (realFlow z) * condition C.B D (realFlow z) = transport C D z := by
  have hi : IntegerFlow (realFlow z) := fun e => ⟨z e,rfl⟩
  rw [condition,and_iff_right hi,bit_and, mul_comm (bit (Charges ..)),← mul_assoc,transport]
  congr 1
  rw [Medium.w,boltz,composed,Real.exp_sum,Blocked,bit_all,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases he : Clear C.B e
  · simp [corridor,channel,he,bit,realFlow,(C.wide e).kernel]
  simp [corridor,channel,he,bit,realFlow]

theorem corridor_density (b : ℝ) (D : Site n → ℝ) :
    Density (corridor C b).w (condition C.B D) := by
  refine ⟨fun _ => bit_nn _,?_⟩
  have ha := (transport_weight C D).sum.hasSum
  have h := realFlow_inj.hasSum_iff (f := fun x => (corridor C b).w x * condition C.B D x)
    (a := ∑' z, transport C D z)
    (fun x hx => not_ne_iff.mp fun hg => hx (condition_support C.B D _ hg))
  exact (h.mp (ha.congr_fun (corridor_eq C b D))).summable

theorem channel_winding {k : ℕ} (hh : huge n k) (b : ℝ) (D : Site n → ℝ) :
    success k C.B * (∑' z, transport C D z) ≤
      2 * ∑' z, transport C D z * bit (flux n (realFlow z) + b ≠ 0) := by
  let M := corridor C b
  let a := condition C.B D
  have ht := winding_event hh (M := M) (corridor_density C b D) (condition_boundary C.B D)
  have h₁ := condition_support C.B D M.w
  have h₂ : Function.support (fun x => M.w x * a x * bit (M.W x ≠ 0)) ⊆
      Set.range realFlow := by
    intro x hx
    exact h₁ (fun he => hx (by change M.w x * a x * _ = 0; exact mul_eq_zero_of_left he _))
  rw [massOf,← realFlow_inj.tsum_eq h₁,← realFlow_inj.tsum_eq h₂] at ht
  simp only [M,a,corridor_eq,Medium.W] at ht
  exact ht

end QXY.Ray
