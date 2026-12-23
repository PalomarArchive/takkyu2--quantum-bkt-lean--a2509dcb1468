module

public import QXY.SideCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local lifting problem. The returned height is multiplied by a rational attenuation. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

def Ratio (a : ℝ) := ∃ q : ℚ, a = q
def Simple (f : Plane → ℝ) := ∀ x, Ratio (f x)

theorem ration_int (i : ℤ) : Ratio (i:ℝ) := ⟨i,by simp⟩
theorem ration_nat (i : ℕ) : Ratio (i:ℝ) := ⟨i,by simp⟩
theorem ration_zero : Ratio 0 := ⟨0,by simp⟩
theorem ration_one : Ratio 1 := ⟨1,by simp⟩

theorem Ratio.mul (ha : Ratio a) (hb : Ratio b) : Ratio (a*b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u*v,by push_cast; rfl⟩

theorem Ratio.add (ha : Ratio a) (hb : Ratio b) : Ratio (a+b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u+v,by push_cast; rfl⟩

theorem Ratio.sub (ha : Ratio a) (hb : Ratio b) : Ratio (a-b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u-v,by push_cast; rfl⟩

theorem Ratio.div (ha : Ratio a) (hb : Ratio b) : Ratio (a/b) := by
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨v,rfl⟩ := hb
  exact ⟨u/v,by push_cast; rfl⟩

theorem ration_total {I : Type} {s : Finset I} {v : I → ℝ}
    (h : ∀ i ∈ s, Ratio (v i)) : Ratio (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ration_zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem Ratio.next (hz : Ratio z) (m : ℕ) : Ratio (nextRatio m z) := by
  have h₃ : Ratio 3 := ⟨3,by norm_num⟩
  have h₄ : Ratio 4 := ⟨4,by norm_num⟩
  exact (((h₄.mul (ration_nat m)).mul hz).add h₃).div ((h₄.mul (ration_nat m)).add (h₃.mul hz))

def Slope (f : Plane → ℝ) (L : ℝ) :=
  ∀ x y, |f x - f y| ≤ (sep x y:ℝ)*L

def Between (m : ℕ) (f : Plane → ℝ) (a b : ℝ) :=
  ∀ x, lev x ≤ m → a ≤ f x ∧ f x ≤ b

structure Shield (r m : ℕ) (z L : ℝ) (f g : Plane → ℝ) : Prop where
  grid : Simple g
  rim : ∀ x, m ≤ lev x → g x = z*f x
  level : ∀ x, lev x ≤ r → g x = g 0
  range : ∀ a b, Between m f a b → Between m g (z*a) (z*b)
  slope : ∀ x y, sep x y ≤ 1 → |g x - g y| ≤ (z+2)*L
  cost : series (edges m) g ≤ series (edges m) f

theorem Shield.empty (hL : 0 ≤ L) (f : Plane → ℝ) (m : ℕ) :
    Shield m m 0 L f (fun _ => 0) := by
  refine ⟨fun _ => ration_zero,fun _ _ => by simp,fun _ _ => rfl,?_,?_,?_⟩
  · simp [Between]
  · intro x y _
    simp
    positivity
  rw [series,series]
  exact sum_le_sum fun e _ => by simpa using sq_nonneg (f e.1-f e.2)

end QXY.Rings
