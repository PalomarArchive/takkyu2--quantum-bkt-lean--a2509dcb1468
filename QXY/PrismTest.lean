module

public import QXY.NormalGoal
public import QXY.TrioExtract
public import QXY.Channels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Condition the rate-three product on all sources and on zero current across blocked edges. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Pulse

open QXY.Ray QXY.Rough

variable {n : ℕ} {P : Finset (Site n) → ℝ}

def Pass (P : Finset (Site n) → ℝ) :=
  ∀ M, PrismClass n M → ∀ B u, Density M.w u → BoundaryOne B u →
    P B * massOf M.w u ≤ 2 * ∑' x, M.w x * u x * bit (M.W x ≠ 0)

def beyond (n : ℕ) (b : ℝ) (z : Current n) := flux n (realFlow z)+b ≠ 0

def streamWeight (B : Finset (Site n)) (D : Site n → ℝ) (p : Bond n → ℤ → ℝ)
    (z : Current n) :=
  (∏ e, if Clear B e then p e (z e) else bit (z e = 0)) * bit (Charges D (realFlow z))

variable (B : Finset (Site n)) (D : Site n → ℝ) (b : ℝ)

def renorm (B : Finset (Site n)) :=
  ∏ e : Bond n, if Clear B e then 1 else (prism.weight 0)⁻¹

theorem renorm_pos : 0 < renorm B := prod_pos fun e _ => by
  split
  · exact zero_lt_one
  exact inv_pos.mpr (prism.weight_pos _)

def forced (B : Finset (Site n)) (D : Site n → ℝ) (x : Stream n) :=
  renorm B * condition B D x

theorem forced_boundary : BoundaryOne B (forced B D) := by
  intro f hf hi hb x
  rw [forced,forced,basic_boundary B D f hf hi hb]

theorem forced_eq (z : Current n) :
    (prism.system n b).w (realFlow z) * forced B D (realFlow z) =
      streamWeight B D (fun _ => approx) z := by
  have hi : IntegerFlow (realFlow z) := fun e => ⟨z e,rfl⟩
  rw [streamWeight,forced,condition,and_iff_right hi,bit_and,mul_comm (bit (Charges ..)),
    ← mul_assoc,← mul_assoc,Blocked,bit_all,renorm,Pixel.system]
  simp only [Pixel.tensor_eq,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  by_cases he : Clear B e
  · simp [he,bit,approx_eq,realFlow]
  by_cases hz : z e = 0 <;> simp [he,realFlow,bit,hz,(prism.weight_pos 0).ne']

theorem forced_support (w : Stream n → ℝ) :
    Function.support (fun x => w x*forced B D x) ⊆ Set.range realFlow := by
  simpa only [forced,mul_assoc] using condition_support B D (fun x => w x * renorm B)

def Reward {Y : Type} (p : ℝ) (A : Y → Prop) (w : Y → ℝ) :=
  p*(∑' y, w y) ≤ 2 * ∑' y, w y * bit (A y)

theorem reward_scale {Y : Type} {w : Y → ℝ} {p : ℝ} {A : Y → Prop}
    {a : ℝ} (ha : 0 ≤ a) (h : Reward p A w) :
    Reward p A (fun y => a * w y) := by
  simp only [Reward,mul_assoc,tsum_mul_left]
  rw [mul_left_comm p, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left h ha

variable (hP : Pass P)
include hP
theorem Pass.blocked (hw : Weight approx) :
    Reward (P B) (beyond n b) (streamWeight B D (fun _ => approx)) := by
  let M := prism.system n b
  let a := forced B D
  have ht (e : Bond n) : Weight (fun j => if Clear B e then approx j else bit (j = 0)) := by
    by_cases h : Clear B e
    · simpa only [h,ite_true] using hw
    simpa only [h,ite_false] using point_weight (0:ℤ)
  have hw' : Weight (streamWeight B D (fun _ => approx)) :=
    (weight_product (D := fun _ => ℤ) (w := fun e j =>
      if Clear B e then approx j else bit (j = 0)) ht).mask _
  have h₁ := forced_support B D M.w
  have ha : Density M.w a := by
    refine ⟨fun _ => mul_nonneg (renorm_pos B).le (bit_nn _),?_⟩
    have h := realFlow_inj.hasSum_iff (f := fun x => M.w x * a x)
      (a := ∑' z, streamWeight B D (fun _ => approx) z) (fun x hx => not_ne_iff.mp fun hg => hx (h₁ hg))
    exact (h.mp (hw'.sum.hasSum.congr_fun fun z => forced_eq B D b z)).summable
  have ht := hP M ⟨b,rfl⟩ B a ha (forced_boundary B D)
  have h₂ : Function.support (fun x => M.w x * a x * bit (M.W x ≠ 0)) ⊆
      Set.range realFlow := by
    intro x hx
    exact h₁ (fun he => hx (by change M.w x * a x * _ = 0; exact mul_eq_zero_of_left he _))
  rw [massOf,← realFlow_inj.tsum_eq h₁,← realFlow_inj.tsum_eq h₂] at ht
  simpa only [M,a,forced_eq,Reward,beyond,Ground.W,show (prism.system n b).shift = b from rfl] using ht

end QXY.Pulse
