module

public import QXY.Corners
public import QXY.StartLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A defect bound on sparse subsets controls the full law of the covering blocks. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough
variable {n : ℕ} {A : Mean (Finset (Site n))} {p : ℝ}

def Isolated (A : Mean (Finset (Site n))) (p : ℝ) :=
  ∀ S, Sparse S → A (fun B => bit (S ⊆ B)) ≤ p^S.card

theorem Isolated.push (h : Isolated A p) (hp : 0 ≤ p) (he : Even (side n)) :
    Tame (A.map (centers he)) (3*p) := by
  intro V
  let F := ↥V → Option Bool
  let X (i : F) := V.attach.image fun x => corner x.val (i x)
  let W (i : F) (B : Finset (Site n)) := bit (Sparse (X i) ∧ (X i).card = V.card ∧ X i ⊆ B)
  have hn (B : Finset (Site n)) : bit (V ⊆ centers he B) ≤ ∑ i : F, W i B := by
    by_cases hh : V ⊆ centers he B
    · obtain ⟨i,hi⟩ := (center_spec he B).trace hh
      refine le_trans (b:=W i B) ?_ (single_le_sum (f:=fun i => W i B)
        (fun _ _ => bit_nn _) (mem_univ i))
      exact bit_mono fun _ => hi
    rw [bit_false hh]
    exact sum_nonneg fun _ _ => bit_nn _
  refine le_trans (A.mono hn) ?_
  rw [A.total]
  have hm (i : F) : A (W i) ≤ p^V.card := by
    by_cases hg : Sparse (X i) ∧ (X i).card = V.card
    · exact (A.mono (f:=W i) (fun _ => bit_mono fun ht => ht.2.2)).trans
        ((h _ hg.1).trans_eq (congrArg (p^·) hg.2))
    have hz : W i = fun _ => 0 := funext fun _ =>
      bit_false fun ht => hg ⟨ht.1,ht.2.1⟩
    rw [hz,A.const]
    exact pow_nonneg hp _
  refine (sum_le_sum (s:=univ) fun i _ => hm i).trans_eq ?_
  simp [F,mul_pow]

end QXY.Polar
