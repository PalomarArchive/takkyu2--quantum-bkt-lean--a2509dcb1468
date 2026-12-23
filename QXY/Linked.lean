module

public import QXY.SymDifference
public import QXY.ExtraSlot
import Mathlib.Tactic.Abel

/-! The local identity for arbitrary linear combinations of the six generators. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

abbrev PairDigit (m : ℕ) := Digit m × Digit m
abbrev PairMat (m : ℕ) := Mat (PairDigit m) ℂ

inductive Linked (m : ℕ) : PairMat m → Mat Color ℂ → Prop
  | gen (a : Letter) : Linked m (physical m a) (fundamental a)
  | add {A B C D} : Linked m A B → Linked m C D → Linked m (A+C) (B+D)
  | smul (c : ℂ) {A B} : Linked m A B → Linked m (c • A) (c • B)

variable {m : ℕ} {L : Type}

theorem Linked.sub {A C : PairMat m} {B D} (a : Linked m A B) (b : Linked m C D) :
    Linked m (A-C) (B-D) := by simpa [sub_eq_add_neg] using a.add (b.smul (-1))

def slotGap (m : ℕ) (w : List (Mat Color ℂ)) := symGap m id w

theorem gap_add (m : ℕ) (p q : List (Mat Color ℂ)) (A B : Mat Color ℂ) :
    slotGap m (p ++ (A+B) :: q) =
      slotGap m (p ++ A :: q) + slotGap m (p ++ B :: q) := by
  cases m <;> simp only [slotGap,symGap,acted,id, List.map_append,List.map_cons,List.prod_append,
    List.prod_cons,act_add,add_mul,mul_add,map_add]
  abel

theorem gap_smul (m : ℕ) (p q : List (Mat Color ℂ)) (c : ℂ) (A : Mat Color ℂ) :
    slotGap m (p ++ (c • A) :: q) = c * slotGap m (p ++ A :: q) := by
  cases m <;> simp only [slotGap,symGap,acted,id,List.map_append,List.map_cons,List.prod_append,
    List.prod_cons,act_smul,Matrix.mul_smul,Matrix.smul_mul,map_smul,smul_eq_mul,mul_sub]

theorem linked_single (p q : List (PairMat m)) (r s : List (Mat Color ℂ))
    (h : ∀ a, (p ++ physical m a :: q).prod.trace = slotGap m (r ++ fundamental a :: s))
    {A B} (he : Linked m A B) :
    (p ++ A :: q).prod.trace = slotGap m (r ++ B :: s) := by
  induction he with
  | gen a => exact h a
  | add _ _ ih ik =>
    rw [gap_add,← ih,← ik]
    simp [List.prod_append,add_mul,mul_add]
  | smul c _ ih =>
    rw [gap_smul,← ih]
    simp [List.prod_append]

theorem linked_prefix {P : L → PairMat m} {T : L → Mat Color ℂ}
    (h : ∀ a, Linked m (P a) (T a)) (w : List L) (u : List Letter) :
    (u.map (physical m) ++ w.map P).prod.trace =
      slotGap m (u.map fundamental ++ w.map T) := by
  induction w generalizing u with
  | nil =>
    simp only [List.map_nil, List.append_nil,slotGap]
    simpa only [symGap,acted,List.map_map,id,Function.comp_def,evalWord] using
      spin_trace_identity m u
  | cons a w ih =>
    rw [List.map_cons,List.map_cons]
    apply linked_single _ _ _ _ _ (h a)
    intro l
    simpa using ih (u ++ [l])

theorem linked_trace {P : L → PairMat m} {T : L → Mat Color ℂ}
    (h : ∀ a, Linked m (P a) (T a)) (w : List L) :
    (w.map P).prod.trace = symGap m T w := by
  have he := linked_prefix h w []
  cases m <;> simpa only [List.map_nil,List.nil_append,slotGap,symGap,acted,List.map_map,id,
    Function.comp_def] using he

end QXY
