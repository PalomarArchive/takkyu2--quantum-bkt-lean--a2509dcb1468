module

public import QXY.UpperSpin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the four bond tests of a vertex under a common budget determined by the three other colors. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Weave

open QXY.Ray QXY.Rough QXY.Mark QXY.Polar QXY.Cascade QXY.Mosaic

variable {m n d : ℕ} {σ τ : State m n} {x : Site n} {a : Arc n} {b : Bool}
variable {s t : Frame n d} {u : Event (TypeArc n)} {E A : Finset (Moment n)} {j k l : ℕ}

def dark (x : Site n) (s : Frame n d) := ∑ a ∈ near x, darkAt s a
def space (σ τ : State m n) (x : Site n) (s : Frame n d) :=
  (95/100*cap m-1/2-reach σ τ x-(max (unlit x true s) (unlit x false s):ℕ))/4
def allowance (σ τ : State m n) (x : Site n) (s : Frame n d) :=
  ((program σ τ x).long - min (dark x s) (program σ τ x).short)/4

def cardAt (σ τ : State m n) (s : Frame n d) (x : Site n) : Endpoint where
  free := allowance σ τ x s
  space := space σ τ x s
  credit := by
    have hh := (trust σ τ x).scope
    unfold allowance
    omega

def openSite (σ τ : State m n) (x : Site n) (s : Frame n d) :=
  dark x s ≤ (program σ τ x).short ∧ 16 ≤ space σ τ x s

def grants (σ τ : State m n) (x : Site n) (s : Frame n d) :=
  bit (openSite σ τ x s) *
    ∏ a ∈ half x true, Mosaic.offer (cardAt σ τ s) (tone s clear) a

theorem grants_nn (σ τ : State m n) (x : Site n) (s : Frame n d) :
    0 ≤ grants σ τ x s :=
  mul_nonneg (bit_nn _) (prod_nonneg fun _ _ => Mosaic.offer_nn ..)

theorem grants_le (σ τ : State m n) (x : Site n) (s : Frame n d) :
    grants σ τ x s ≤ 1 :=
  (mul_le_of_le_one_left (prod_nonneg fun _ _ => Mosaic.offer_nn ..) (bit_le _)).trans
    (prod_le_one₀ (fun _ _ => Mosaic.offer_nn ..) fun _ _ => Mosaic.offer_le ..)

theorem grant_guard (h : grants σ τ x s ≠ 0) : openSite σ τ x s := by
  by_contra he
  exact h (by rw [grants,bit_false he,zero_mul])

theorem grant_active (h : grants σ τ x s ≠ 0) (ha : a ∈ half x true) :
    (cardAt σ τ s x).accept (groupSlots n d (tone s clear) a.1) ≠ 0 := by
  have he : x = src a := (mem_filter.mp ha).2
  have hz : Mosaic.offer (cardAt σ τ s) (tone s clear) a ≠ 0 := by
    intro h₁
    exact h (by rw [grants,prod_eq_zero ha h₁,mul_zero])
  rw [he]
  exact ((lt_of_le_of_ne (Mosaic.offer_nn ..) hz.symm).trans_le (at_source ..)).ne'

theorem reverse_half (x : Site n) : half x false = (half x true).image rev := by
  ext a
  simp only [half,mem_filter,mem_univ,true_and,mem_image,Bool.false_eq_true,ite_false,ite_true]
  exact ⟨fun ha => ⟨rev a,by simpa,rev_rev a⟩,by rintro ⟨a,ha,rfl⟩; simpa⟩

end QXY.Weave
