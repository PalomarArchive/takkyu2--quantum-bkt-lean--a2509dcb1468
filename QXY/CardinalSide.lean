module

public import QXY.InwardEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Enumerate the two kinds of square edges using quarter turns. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

abbrev Face := Bool × Bool

def spinPoint : Face → ℤ → ℤ → Plane
  | (false,false), i, j => (i,j)
  | (false,true), i, j => (-j,i)
  | (true,false), i, j => (-i,-j)
  | (true,true), i, j => (j,-i)

def slot (m i : ℕ) : ℤ := (i:ℤ)-m

def rail (m : ℕ) (b : Face × ℕ) : Edge :=
  (spinPoint b.1 (m+1) (slot m b.2),spinPoint b.1 m (slot m b.2))
def sideEdge (m : ℕ) (b : Face × ℕ) : Edge :=
  (spinPoint b.1 m (slot m b.2),spinPoint b.1 m (slot m b.2+1))

theorem rails (m : ℕ) : radial (m+1) ⊆
    (univ ×ˢ range (2*m+1)).image (rail m) := by
  rintro ⟨⟨i,j⟩,⟨s,t⟩⟩ he
  have ⟨hn,hx,hy⟩ := in_radial.mp he
  replace hx := (rim_cases hx).2.2.2.2
  replace hy := core_cases hy
  simp only [neighbor,stepTo] at hn hx hy
  have hx' : (i = m+1 ∧ s=m ∧ j=t) ∨ (-i=m+1 ∧ s= -(m:ℤ) ∧ j=t) ∨
      (j=m+1 ∧ t=m ∧ i=s) ∨ (-j=m+1 ∧ t= -(m:ℤ) ∧ i=s) := by rcases hn with (_|_)|(_|_) <;> omega
  clear hx hn
  apply mem_image.mpr
  rcases hx' with h|h|h|h
  · refine ⟨((false,false),(j+m).toNat),?_,?_⟩ <;> simp [rail,slot,spinPoint] <;> omega
  · refine ⟨((true,false),(-j+m).toNat),?_,?_⟩ <;> simp [rail,slot,spinPoint] <;> omega
  · refine ⟨((false,true),(-i+m).toNat),?_,?_⟩ <;> simp [rail,slot,spinPoint] <;> omega
  refine ⟨((true,true),(i+m).toNat),?_,?_⟩ <;> simp [rail,slot,spinPoint] <;> omega

theorem flanks (m : ℕ) : rim m ⊆ (univ ×ˢ range (2*m)).image (sideEdge m) := by
  rintro ⟨⟨i,j⟩,⟨s,t⟩⟩ he
  have ⟨hn,hx,hy⟩ := in_rim.mp he
  replace hx := rim_cases hx
  replace hy := rim_cases hy
  simp only [along] at hn hx hy
  apply mem_image.mpr
  rcases hn with h|h|h|h
  · refine ⟨((true,true),(i+m).toNat),?_,?_⟩ <;> simp [sideEdge,slot,spinPoint] <;> omega
  · refine ⟨((false,false),(j+m).toNat),?_,?_⟩ <;> simp [sideEdge,slot,spinPoint] <;> omega
  · refine ⟨((false,true),(-i+m).toNat),?_,?_⟩ <;> simp [sideEdge,slot,spinPoint] <;> omega
  refine ⟨((true,false),(-j+m).toNat),?_,?_⟩ <;> simp [sideEdge,slot,spinPoint] <;> omega

theorem count_sides {s : Finset Edge} {t : Face × ℕ → Edge} {f : Plane → ℝ} {b : ℕ → ℝ}
    (h : s ⊆ (univ ×ˢ range m).image t)
    (h' : ∀ i j, j < m → (f (t (i,j)).1 - f (t (i,j)).2)^2 = b j) :
    series s f ≤ 4 * ∑ j ∈ range m, b j := by
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (s:=univ ×ˢ range m) (g:=t) (f:=fun e => (f e.1 - f e.2)^2) (fun _ _ => sq_nonneg _)).trans ?_
  rw [sum_product]
  have hh : (univ : Finset Face).card = 4 := by decide
  simp_rw [show ∀ i, ∑ j ∈ range m, (f (t (i,j)).1 - f (t (i,j)).2)^2 =
      ∑ j ∈ range m, b j from fun i => sum_congr rfl fun j hj => h' i j (mem_range.mp hj)]
  rw [sum_const,hh,nsmul_eq_mul,Nat.cast_ofNat]

end QXY.Rings
