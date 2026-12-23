module

public import QXY.BoxPair
import Mathlib.Tactic.Module

/-! A difference of two sandwich operations. Nesting two differences makes
a crossed, time-ordered covariance without reordering coincident insertions. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

def copies (A B : Mat (X → D) ℂ) := duplicated false A * duplicated true B

theorem copies_mul (A B C F : Mat (X → D) ℂ) :
    copies A B * copies C F = copies (A*C) (B*F) := by
  rw [copies,copies,copies,map_mul,map_mul,Matrix.mul_assoc,← Matrix.mul_assoc
    (duplicated true _),← dup_comm]
  simp only [Matrix.mul_assoc]

theorem copies_exp (A : Mat (X → D) ℂ) :
    copies (exp A) (exp A) = exp (duplicated false A + duplicated true A) := by
  rw [Matrix.exp_add_of_commute _ _ (dup_comm A A),copies,dup_exp,dup_exp]

theorem copies_trace (A B : Mat (X → D) ℂ) : (copies A B).trace = A.trace * B.trace :=
  dup_trace ..

def sandwich (A B : Mat (X → D) ℂ) (M : Mat (X → D × D) ℂ) :=
  duplicated true A * M * duplicated true B -
  duplicated false A * M * duplicated false B

theorem sandwich_split (A B : Mat (X → D) ℂ) (M : Mat (X → D × D) ℂ) :
    sandwich A B M = (1/2:ℂ) •
      ((duplicated false A + duplicated true A) * M * (duplicated true B - duplicated false B) +
       (duplicated true A - duplicated false A) * M * (duplicated false B + duplicated true B)) := by
  simp only [sandwich,add_mul,sub_mul,mul_add,mul_sub]
  module

theorem sandwich_sub (A B : Mat (X → D) ℂ) (M N : Mat (X → D × D) ℂ) :
    sandwich A B (M-N) = sandwich A B M - sandwich A B N := by
  simp only [sandwich,mul_sub,sub_mul]
  abel

theorem sandwich_copies (A B C F : Mat (X → D) ℂ) :
    sandwich A B (copies C F) = copies C (A*F*B) - copies (A*C*B) F := by
  have h₁ (R : Mat (X → D) ℂ) : duplicated true R = copies 1 R := by simp [copies]
  have h₂ (R : Mat (X → D) ℂ) : duplicated false R = copies R 1 := by simp [copies]
  rw [sandwich,h₁,h₁,h₂,h₂,copies_mul,copies_mul,copies_mul,copies_mul]
  simp only [one_mul,mul_one]

def fourTrace {I K : Type} [Fintype I] [CommRing K] (E A F B : Mat I K) :=
  (E*A*F*B).trace

theorem sandwich_trace (E F A B C H : Mat (X → D) ℂ) :
    (copies E E * sandwich A B (sandwich C H (copies F F))).trace =
      2 * (fourTrace E (A*C) F (H*B) * (E*F).trace -
        fourTrace E A F B * fourTrace E C F H) := by
  simp only [sandwich_copies,sandwich_sub,mul_sub,copies_mul,trace_sub,copies_trace,
    fourTrace,Matrix.mul_assoc]
  ring

theorem sandwich_positive {L : Type} {G : L → Mat (X → D × D) ℂ}
    {A B : Mat (X → D) ℂ} {M : Mat (X → D × D) ℂ}
    (ha : Generated G (duplicated false A + duplicated true A))
    (hb : Generated G (duplicated true A - duplicated false A))
    (hc : Generated G (duplicated false B + duplicated true B))
    (hd : Generated G (duplicated true B - duplicated false B))
    (h : Generated G M) : Generated G (sandwich A B M) := by
  rw [sandwich_split]
  exact Generated.smul ⟨1/2,by norm_num,by norm_num⟩
    (((ha.mul h).mul hd).add ((hb.mul h).mul hc))

end QXY
