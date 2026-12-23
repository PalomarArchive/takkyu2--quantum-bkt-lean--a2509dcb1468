module

public import QXY.TwinTime
public import QXY.Offer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify each fibre of the difference of two counts with a single series. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}

open QXY.Rough

variable {X Y : Type} {f g : X → ℝ} {G : X → Y}

def slice (G : X → Y) (f : X → ℝ) (y : Y) := ∑' x, f x * bit (G x = y)

theorem to_slice (G : X → Y) (h : Weight f) : Push f G (slice G f) :=
  fun y => (h.mask (fun x => G x = y)).sum.hasSum

theorem slice_le (hf : Weight f) (hg : Weight g) (h : ∀ x, f x ≤ g x) (G : X → Y) (a : Y) :
    slice G f a ≤ slice G g a :=
  hasSum_le (fun x => mul_le_mul_of_nonneg_right (h x) (bit_nn _)) (to_slice G hf a) (to_slice G hg a)

def current (z : ℕ × ℕ) := (z.1:ℤ)-z.2

theorem slice_series {w : ℕ × ℕ → ℝ} {F : ℤ → ℝ} (hh : Push w current F)
    (hs : ∀ a b, w (a,b) = w (b,a)) (j : ℤ) :
    HasSum (fun k => w (j.natAbs+k,k)) (F j) := by
  rcases show j = (j.natAbs:ℤ) ∨ j = -(j.natAbs:ℤ) by omega with h|h
  · let e := fun k : ℕ => (j.natAbs+k,k)
    have hi : Function.Injective e := fun _ _ he => congrArg Prod.snd he
    refine ((hi.hasSum_iff ?_).mpr (hh j)).congr_fun fun k => ?_
    · rintro ⟨x,y⟩ hy
      have hn : (x:ℤ)-y ≠ j := fun h₁ => hy ⟨y,Prod.ext (by dsimp [e]; omega) rfl⟩
      simp [bit,current,hn]
    simp only [Function.comp_apply,e,current,bit_true (show ((↑(j.natAbs+k):ℤ)-k) = j by omega),mul_one]
  let e := fun k : ℕ => (k,j.natAbs+k)
  have hi : Function.Injective e := fun _ _ he => congrArg Prod.fst he
  refine ((hi.hasSum_iff ?_).mpr (hh j)).congr_fun fun k => ?_
  · rintro ⟨x,y⟩ hy
    have hn : (x:ℤ)-y ≠ j := fun h₁ => hy ⟨x,Prod.ext rfl (by dsimp [e]; omega)⟩
    simp [bit,current,hn]
  simp only [Function.comp_apply,e,current,bit_true (show (k:ℤ)-↑(j.natAbs+k) = j by omega),mul_one]
  exact hs ..

theorem basis_abs (j : ℤ) : basis j = basis j.natAbs := by
  rcases show j = (j.natAbs:ℤ) ∨ j = -(j.natAbs:ℤ) by omega with h|h
  · exact congrArg basis h
  exact (congrArg basis h).trans (basis_even _)

end QXY.Mosaic
