module

public import QXY.FilmPrice
public import QXY.SquareWin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real Gaussian measure restricted to currents is the integer weight with the prescribed sources. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Rough QXY.Cluster
variable {E : ℝ} {M : Ground n}

def basis (j : ℤ) := mural.weight j
theorem basis_pos (j : ℤ) : 0 < basis j := mural.weight_pos _
theorem basis_even (j : ℤ) : basis (-j) = basis j := by
  rw [basis,basis,Int.cast_neg]
  exact dots_good.symmetric j

variable (B : Finset (Site n)) (D : Site n → ℝ) (b : ℝ)

def purity (B : Finset (Site n)) :=
  ∏ e : Bond n, if Clear B e then 1 else (mural.weight 0)⁻¹

theorem purity_pos : 0 < purity B := prod_pos fun e _ => by
  split
  · exact zero_lt_one
  exact inv_pos.mpr (mural.weight_pos _)

def extension (B : Finset (Site n)) (D : Site n → ℝ) (x : Stream n) :=
  purity B * condition B D x

theorem extension_boundary : BoundaryOne B (extension B D) := by
  intro f hf hi hb x
  rw [extension,extension,basic_boundary B D f hf hi hb]

theorem extension_eq (z : Current n) :
    (mural.system n b).w (realFlow z) * extension B D (realFlow z) =
      streamWeight B D (fun _ => basis) z := by
  have hi : IntegerFlow (realFlow z) := fun e => ⟨z e,rfl⟩
  rw [streamWeight,extension,condition,and_iff_right hi,bit_and,mul_comm (bit (Charges ..)),
    ← mul_assoc,← mul_assoc,Blocked,bit_all,purity,Pixel.system]
  simp only [Pixel.tensor_eq,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun e _ => ?_
  by_cases he : Clear B e
  · simp [he,bit,basis,realFlow]
  by_cases hz : z e = 0 <;> simp [he,realFlow,bit,hz,(mural.weight_pos 0).ne']

theorem extension_support (w : Stream n → ℝ) :
    Function.support (fun x => w x*extension B D x) ⊆ Set.range realFlow := by
  simpa only [extension,mul_assoc] using condition_support B D (fun x => w x * purity B)

end QXY.Mosaic
