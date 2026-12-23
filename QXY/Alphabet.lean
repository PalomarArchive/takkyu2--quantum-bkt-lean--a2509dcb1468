module

public import QXY.VolumeCap
public import QXY.Terms
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive word alphabet for hopping and diagonal events. The scalar shift is kept free. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix NormedSpace QXY.Ray

variable {m n ν : ℕ} {s β : ℝ} {u : Site n → ℝ} {w : Arc n → ℝ}

abbrev Glyph (n : ℕ) := Arc n ⊕ Site n
abbrev Page (n : ℕ) := (l : ℕ) × (Fin l → Glyph n)

def script (p : Page n) := List.ofFn p.2
def arcs (v : List (Glyph n)) : List (Arc n) := v.filterMap Sum.getLeft?
def hops (p : Page n) := arcs (script p)

@[simp] theorem arcs_nil (n : ℕ) : arcs (n:=n) [] = [] := rfl

@[simp] theorem arcs_hop (e : Arc n) (v : List (Glyph n)) :
    arcs (.inl e :: v) = e :: arcs v := rfl

@[simp] theorem arcs_site (x : Site n) (v : List (Glyph n)) :
    arcs (.inr x :: v) = arcs v := rfl

def room (m ν : ℕ) := (m+ν+2:ℝ)^2

def Height (m ν : ℕ) (s : ℝ) := room m ν ≤ s

theorem high_self (m ν : ℕ) : Height m ν (room m ν) := le_rfl

theorem Height.drop {k : ℕ} (h : Height k ν s) (hk : m ≤ k) : Height m ν s :=
  le_trans (pow_le_pow_left₀ (by positivity) (by gcongr) 2) h

theorem Height.bounds (h : Height m ν s) (j : Digit m) :
    ((j.val:ℝ)-ν)^2 ≤ s := by
  refine le_trans ?_ h
  have hj : (j.val:ℝ) < m+2 := by exact_mod_cast j.isLt
  rw [room,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) ν,Nat.cast_nonneg (α:=ℝ) j.val])) _

def Slots (u : Site n → ℝ) := ∀ x, u x ≤ 1
def standard (n : ℕ) := fun _ : Site n => (1:ℝ)
def pureRate (n : ℕ) := fun _ : Arc n => (1:ℝ)

theorem standard_slots (n : ℕ) : Slots (standard n) := fun _ => le_rfl

def letter (m ν : ℕ) (s : ℝ) (u : Site n → ℝ) : Glyph n → Op m n
  | .inl e => jumpOp m e
  | .inr x => s • (1:Op m n) - u x • well m ν x

theorem stay_eq (m ν : ℕ) (s : ℝ) (u : Site n → ℝ) (x : Site n) :
    letter m ν s u (.inr x) =
      diagonal (fun σ : State m n => s - u x * (((σ x).val:ℝ)-ν)^2) := by
  ext σ τ
  simp only [letter,well,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    diagonal_apply]
  split <;> simp

theorem letter_nn (hs : Height m ν s) (hu : Slots u) (a : Glyph n) :
    PositiveEntries (letter m ν s u a) := by
  rcases a with e|x
  · exact move_nn m _ _
  intro σ τ
  rw [stay_eq,diagonal_apply]
  split
  · exact sub_nonneg.mpr ((mul_le_of_le_one_left (sq_nonneg _) (hu x)).trans (hs.bounds _))
  exact le_rfl

def run (m ν : ℕ) (s : ℝ) (u : Site n → ℝ) (v : List (Glyph n)) :=
  (v.map (letter m ν s u)).prod

theorem run_nn (hs : Height m ν s) (hu : Slots u) (v : List (Glyph n)) :
    PositiveEntries (run m ν s u v) := by
  induction v with
  | nil => exact positive_one
  | cons a _ h => exact (letter_nn hs hu a).mul h

def liftRate (w : Arc n → ℝ) : Glyph n → ℝ := Sum.elim w (fun _ => 1)
def shift (n : ℕ) (s : ℝ) := (Fintype.card (Site n):ℝ) * s
def field (m ν : ℕ) (u : Site n → ℝ) (w : Arc n → ℝ) :=
  box ν u (traffic m w)

theorem letters_sum (m ν : ℕ) (s : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) :
    ∑ a : Glyph n, liftRate w a • letter m ν s u a =
      field m ν u w + shift n s • (1 : Op m n) := by
  rw [Fintype.sum_sum_type]
  simp only [liftRate,Sum.elim_inl,Sum.elim_inr,letter,one_smul,sum_sub_distrib,
    sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,field,box,pinning,traffic,neg_smul,sum_neg_distrib,
    shift,mul_smul]
  abel

theorem run_rate (m ν : ℕ) (s : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ)
    (v : List (Glyph n)) :
    (v.map fun a => liftRate w a • letter m ν s u a).prod =
      factor w (arcs v) • run m ν s u v := by
  induction v with
  | nil => simp [run,factor]
  | cons a v ih =>
    rw [List.map_cons,List.prod_cons,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    cases a <;> simp [factor,run,liftRate]

end QXY.Bose
