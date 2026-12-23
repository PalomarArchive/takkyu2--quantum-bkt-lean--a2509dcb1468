module

public import QXY.RealBoard
public import QXY.BoxPair
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Column insertions respecting spin reversal. A dominating constant column persists in the time limit. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Matrix Filter Topology NormedSpace
open scoped ComplexConjugate Matrix.Norms.Operator

variable {n p m : ℕ} {X : Type} {c : ℝ}

def display (m : ℕ) (c : ℝ) (n : ℕ) (B : Coord n → Mat (Column m n) ℂ) :=
  (exp (grouped m c n n 0 0) * tensor B).trace.re

theorem display_limit (hc : 0 ≤ c) (B : Coord n → Mat (Column m n) ℂ) :
    Tendsto (fun k => (cycleProd (fun x => columnMat k c 0 (B x))).trace.re)
      atTop (𝓝 (display m c n B)) := by
  have he (x : Coord n) (k : ℕ) :
      seamColumn 0 x (columnMat k c 0 (B x)) = columnMat k c 0 (B x) := by
    ext i j; simp [seamColumn,phase,vAngles]
  have ht := (traceLinearMap (Coord n → Column m n) ℂ ℂ).continuous_of_finiteDimensional
    |>.continuousAt.tendsto.comp ((clockStep_limit m c n n 0 0).mul_const (tensor B))
  refine (Complex.continuous_re.continuousAt.tendsto.comp ht).congr fun k => ?_
  change (clockStep m c n n 0 0 k * tensor B).trace.re = _
  simp only [clock_contract hc,he]

variable [Fintype X]

theorem dominate_limit {a : ℕ → ℝ} {b : X → ℕ → ℝ} {r : ℝ} {s : X → ℝ}
    (ha : Tendsto a atTop (𝓝 r)) (hb : ∀ x, Tendsto (b x) atTop (𝓝 (s x)))
    (h : ∀ i, ∃ x, a i ≤ b x i) : ∃ x, r ≤ s x := by
  by_contra! he
  have ht : ∀ᶠ i in atTop, ∀ x, b x i < a i :=
    eventually_all.mpr fun x => (hb x).eventually_lt ha (he x)
  obtain ⟨i,hi⟩ := ht.exists
  obtain ⟨x,hx⟩ := h i
  exact (hi x).not_ge hx

theorem spread_columns (hn : Even (side n)) (hc : 0 ≤ c) (B : X → Mat (Column m n) ℂ)
    (hB : ∀ y, Mirror (reflectSpin m (Coord n)) (B y) (B y)) (f : Coord n → X) :
    ∃ y, display m c n (B ∘ f) ≤ display m c n (fun _ => B y) := by
  refine dominate_limit (display_limit hc (B ∘ f))
    (fun y => display_limit hc (fun _ : Coord n => B y)) ?_
  intro k
  obtain ⟨y,hy⟩ := board_cycle hn (fun x => columnMat k c 0 (B x))
    (fun x => column_reflect (hB x) k c 0) f
  refine ⟨y,?_⟩
  rw [cycle_const]
  exact hy

omit [Fintype X] in
def tiling (m : ℕ) (c : ℝ) (A : X → Mat (Digit m) ℂ) (f : Site n → X) :=
  (exp (boxGen m c n n) * tensor (A ∘ f)).trace.re

omit [Fintype X] in
theorem tile_swap (m : ℕ) (c : ℝ) (A : X → Mat (Digit m) ℂ) (f : Site n → X) :
    tiling m c A f = tiling m c A (fun x => f x.swap) := by
  let e : Site n ≃ Site n := Equiv.prodComm _ _
  have he : renameMat (renameSites (Digit m) e) (boxGen m c n n) = boxGen m c n n := by
    refine network_rename m c _ (swapEdge n n) ?_ (fun _ _ => rfl)
    rintro ⟨⟨u,v⟩,b⟩ r
    cases b <;> cases r <;> rfl
  have ht : renameMat (renameSites (Digit m) e) (tensor (A ∘ f)) =
      tensor (A ∘ (fun x : Site n => f x.swap)) := rename_tensor _ fun _ => rfl
  rw [tiling,tiling,← rename_trace (renameSites (Digit m) e),map_mul,rename_exp,he,ht]

omit [Fintype X] in
theorem tile_display (m : ℕ) (c : ℝ) (A : X → Mat (Digit m) ℂ) (f : Site n → X) :
    tiling m c A f = display m c n (fun x => tensor (fun y => A (f (x,y)))) := by
  rw [tiling,boxGen_zero,← rename_trace (regroup m n n),map_mul,rename_exp,grouped_eq,
    regroup,group_tensor]
  rfl

omit [Fintype X] in
def SymTiles (A : X → Mat (Digit m) ℂ) := ∀ x, Mirror Fin.revPerm (A x) (A x)

omit [Fintype X] in
theorem mirror_tiles {A : X → Mat (Digit m) ℂ} (hA : SymTiles A) (f : Coord n → X) :
    Mirror (reflectSpin m (Coord n)) (tensor (A ∘ f)) (tensor (A ∘ f)) := by
  intro i j
  rw [tensor,Matrix.of_apply,Matrix.of_apply,map_prod]
  exact prod_congr rfl fun x _ => hA (f x) (i x) (j x)

theorem tile_column (hn : Even (side n)) (hc : 0 ≤ c) {A : X → Mat (Digit m) ℂ}
    (hA : SymTiles A) (f : Site n → X) :
    ∃ g : Coord n → X, tiling m c A f ≤ tiling m c A (fun x => g x.2) := by
  obtain ⟨g,hg⟩ := spread_columns hn hc (fun g : Coord n → X => tensor (A ∘ g))
    (mirror_tiles hA) (fun x y => f (x,y))
  refine ⟨g,?_⟩
  rw [tile_display,tile_display]
  exact hg

theorem board_square (hn : Even (side n)) (hc : 0 ≤ c) {A : X → Mat (Digit m) ℂ}
    (hA : SymTiles A) (f : Site n → X) :
    ∃ x, tiling m c A f ≤ tiling m c A (fun _ : Site n => x) := by
  obtain ⟨g,hg⟩ := tile_column hn hc hA f
  rw [tile_swap m c A (fun x : Site n => g x.2)] at hg
  obtain ⟨x,hx⟩ := spread_columns hn hc (fun x : X => tensor (fun _ : Coord n => A x))
    (fun x => mirror_tiles hA (fun _ => x)) g
  refine ⟨x,hg.trans ?_⟩
  rw [tile_display,tile_display]
  exact hx

end QXY.Ray
