module

public import QXY.Counts
import Mathlib.Tactic.Ring

/-! Four color occupations and their two margins. Removing one 00 and one 11 preserves
both signed weights. The uncancelled occupations have multiplicity one at every weight. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

abbrev Color := Bool × Bool
abbrev Grid (k : ℕ) := Fin (k+1) × Fin (k+1)

variable {k : ℕ}

def four {α : Type} (a b c d : α) : Color → α
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

theorem count_four (a : Counts k Color) :
    a.val (true,true) + a.val (true,false) + (a.val (false,true) + a.val (false,false)) = k := by
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool] using a.property

theorem four_ext {a b : Counts k Color}
    (h₀ : a.val (false,false) = b.val (false,false))
    (h₁ : a.val (false,true) = b.val (false,true))
    (h₂ : a.val (true,false) = b.val (true,false))
    (h₃ : a.val (true,true) = b.val (true,true)) : a = b := by
  apply Subtype.ext
  funext ⟨i,j⟩
  cases i <;> cases j <;> assumption

def margins (a : Counts k Color) : Grid k :=
  (⟨a.val (true,true) + a.val (true,false), by have := count_four a; omega⟩,
   ⟨a.val (true,true) + a.val (false,true), by have := count_four a; omega⟩)

def occupancyRim (a : Counts k Color) := a.val (false,false) = 0 ∨ a.val (true,true) = 0

theorem margins_inj {a b : Counts k Color} (ha : occupancyRim a) (hb : occupancyRim b)
    (he : margins a = margins b) : a = b := by
  have hu := count_four a
  have hv := count_four b
  have h₁ := congrArg (fun p => p.1.val) he
  have h₂ := congrArg (fun p => p.2.val) he
  simp only [margins] at h₁ h₂
  unfold occupancyRim at ha hb
  apply four_ext <;> omega

theorem margins_surj (p : Grid k) : ∃ a, occupancyRim a ∧ margins a = p := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := p
  let a : Counts k Color := ⟨four (k-(x+y)) (y-(x+y-k)) (x-(x+y-k)) (x+y-k),by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, four]; omega⟩
  refine ⟨a, ?_, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
    simp only [margins, occupancyRim, a, four] <;> omega

def addDiagonal (a : Counts k Color) : Counts (k+2) Color :=
  ⟨four (a.val (false,false)+1) (a.val (false,true)) (a.val (true,false)) (a.val (true,true)+1),
    by have := count_four a; simp only [Fintype.sum_prod_type, Fintype.sum_bool, four]; omega⟩

theorem addDiagonal_inj : Function.Injective (addDiagonal (k := k)) := by
  intro a b h
  have he (c : Color) := congrArg (fun t : Counts (k+2) Color => t.val c) h
  apply four_ext
  · exact Nat.add_right_cancel (he (false,false))
  · exact he (false,true)
  · exact he (true,false)
  · exact Nat.add_right_cancel (he (true,true))

theorem addDiagonal_surj (a : Counts (k+2) Color) (h : ¬occupancyRim a) : ∃ b, addDiagonal b = a := by
  have ht := count_four a
  unfold occupancyRim at h
  let b : Counts k Color :=
    ⟨four (a.val (false,false)-1) (a.val (false,true)) (a.val (true,false)) (a.val (true,true)-1),
      by simp only [Fintype.sum_prod_type, Fintype.sum_bool, four]; omega⟩
  refine ⟨b, four_ext ?_ rfl rfl ?_⟩ <;> simp only [addDiagonal, b, four] <;> omega

def wtGrid (p : Grid k) (b : Bool) : ℂ :=
  2 * ((if b then p.2 else p.1).val : ℂ) - k

def wtColor (b : Bool) (c : Color) : ℂ := if (if b then c.2 else c.1) then 1 else -1

theorem weight_margins (a : Counts k Color) (b : Bool) :
    ∑ c, (a.val c : ℂ) * wtColor b c = wtGrid (margins a) b := by
  have he : (a.val (true,true) : ℂ) + a.val (true,false) +
      (a.val (false,true) + (a.val (false,false):ℂ)) = k := by exact_mod_cast count_four a
  cases b <;> simp [Fintype.sum_prod_type, wtColor, wtGrid, margins, ← he] <;> ring

theorem wtGrid_add (a : Counts k Color) :
    wtGrid (margins (addDiagonal a)) = wtGrid (margins a) := by
  funext b
  cases b <;> simp [wtGrid, margins, addDiagonal, four] <;> ring

def weightSum (k : ℕ) (f : (Bool → ℂ) → ℂ) :=
  ∑ a : Counts k Color, f (wtGrid (margins a))

theorem weight_rim (k : ℕ) (f : (Bool → ℂ) → ℂ) :
    ∑ a : Counts k Color with occupancyRim a, f (wtGrid (margins a)) = ∑ p : Grid k, f (wtGrid p) := by
  refine sum_bij (fun a _ => margins a) (fun _ _ => mem_univ _) (fun _ ha _ hb =>
    margins_inj (mem_filter.mp ha).2 (mem_filter.mp hb).2) ?_ (fun _ _ => rfl)
  intro p _
  obtain ⟨a,ha,he⟩ := margins_surj p
  exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,he⟩

theorem weight_base (f : (Bool → ℂ) → ℂ) :
    weightSum 1 f = ∑ p : Grid 1, f (wtGrid p) := by
  rw [weightSum, ← weight_rim, filter_true_of_mem]
  intro a _
  have := count_four a
  unfold occupancyRim
  omega

theorem weight_step (k : ℕ) (f : (Bool → ℂ) → ℂ) :
    weightSum (k+2) f = (∑ p : Grid (k+2), f (wtGrid p)) + weightSum k f := by
  rw [weightSum, ← sum_filter_add_sum_filter_not _ occupancyRim, weight_rim]
  congr 1
  symm
  refine sum_bij (fun a _ => addDiagonal a) (fun a _ => mem_filter.mpr
    ⟨mem_univ _, by simp [occupancyRim,addDiagonal,four]⟩)
    (fun _ _ _ _ he => addDiagonal_inj he) ?_ (fun _ _ => by rw [wtGrid_add])
  intro a ha
  obtain ⟨b,hb⟩ := addDiagonal_surj a (mem_filter.mp ha).2
  exact ⟨b,mem_univ _,hb⟩

end QXY
