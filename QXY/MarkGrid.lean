module

public import QXY.EventCloud
public import QXY.FairShare
public import QXY.HalfStar
public import QXY.Offer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four independent streams on each directed bond, corresponding to endpoint marks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Rough QXY.Pulse QXY.Polar
variable {m n d : ℕ} {x : Site n} {a : Arc n} {σ τ : State m n}

abbrev Tint := Bool × Bool
abbrev TypeArc (n : ℕ) := Arc n × Tint
abbrev Frame (n d : ℕ) := Schedule d (TypeArc n)

def clear : Tint := (false,false)
def tone (s : Frame n d) (k : Tint) : Script n d := fun a => s (a,k)
def markAt (x : Site n) (a : Arc n) (k : Tint) :=
  (x = src a ∧ k.1 = true) ∨ (x = dst a ∧ k.2 = true)

def spot (x : Site n) (s : Frame n d) := inc x (cloud Prod.fst s)

def chosen (x : Site n) (s : Frame n d) :=
  ((events s).filter (fun u => markAt x u.label.1 u.label.2)).image (markTime Prod.fst)

def nAt (s : Frame n d) (a : Arc n) : ℕ := ∑ k, (s (a,k)).1
def easy (x : Site n) (s : Frame n d) := ∀ a, hit x a → nAt s a ≤ 42

def darkAt (s : Frame n d) (a : Arc n) := ∑ k ∈ univ.erase clear, (s (a,k)).1
def unlit (x : Site n) (b : Bool) (s : Frame n d) := ∑ a ∈ half x b, darkAt s a
def through (x : Site n) (b : Bool) (s : Frame n d) := ∑ a ∈ half x b, nAt s a
def countNear (x : Site n) (s : Frame n d) := ∑ a ∈ near x, nAt s a
def regular (σ τ : State m n) (x : Site n) (s : Frame n d) :=
  InsideMeter σ τ x ∧ easy x s ∧ ∀ b, (through x b s:ℝ) ≤ slack σ τ x

def book (s : Frame n d) := (reading s).map Prod.fst

def balanced (σ τ : State m n) (s : Frame n d) :=
  ∀ x, ((σ x).val:ℝ) + changeAt Prod.fst x s = (τ x).val

variable {s t : Frame n d}

theorem index_le (s : Frame n d) (a : Arc n) (k : Tint) : (s (a,k)).1 ≤ nAt s a :=
  single_le_sum (f := fun z => (s (a,z)).1) (fun _ _ => Nat.zero_le _) (mem_univ k)

theorem frequency_eq (s : Frame n d) (a : Arc n) : Ray.frequency a (book s) = nAt s a := by
  rw [Ray.frequency,book,List.map_map,reading_sum,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ h => by simp [h])]
  simp [nAt]

theorem easy_iff : easy x s ↔ ¬Crowded 42 (book s) x := by
  simp only [easy,Crowded,not_not,frequency_eq]

theorem change_book (x : Site n) (s : Frame n d) :
    changeAt Prod.fst x s = ((book s).map (jump x)).sum := by
  rw [book,List.map_map,reading_sum]
  simp [changeAt,mul_comm]

theorem dark_le (x : Site n) (b : Bool) (s : Frame n d) : unlit x b s ≤ through x b s :=
  sum_le_sum fun _ _ => sum_le_sum_of_subset (erase_subset ..)

theorem regular_iff : regular σ τ x s ↔ ValidWord σ τ x (book s) := by
  simp only [regular,easy_iff,ValidWord,directed,frequency_eq,through]

theorem localCount_eq (x : Site n) (s : Frame n d) :
    localCount x (book s) = countNear x s := by simp only [localCount,frequency_eq,countNear]

end QXY.Mark
