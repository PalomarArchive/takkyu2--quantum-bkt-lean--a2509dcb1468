module

public import QXY.Push
public import QXY.Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact pushforward from arbitrary clock labels to a signed current on one bond. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {X Y : Type} {p : X → ℝ} {d : ℤ → ℝ}

theorem push_diff (h : CountLaw d) :
    Push (fun x : ℤ × ℤ => d x.1*d x.2) (fun x => x.1-x.2) (difference d) := by
  intro j
  let e := fun k : ℤ => (k+j,k)
  have hi : Function.Injective e := fun _ _ he => congrArg Prod.snd he
  apply (hi.hasSum_iff ?_).mp
  · exact (h.pair_sum j).congr_fun fun x => by simp [pairWt,e,bit]
  rintro ⟨x,y⟩ hy
  have hn : x-y ≠ j := fun h₁ => hy ⟨y,by simp [e]; omega⟩
  simp [bit,hn]

theorem push_int {w : ℕ → ℝ} :
    Push w (fun k => (k:ℤ)) (onInt w) := by
  intro j
  rcases lt_or_ge j 0 with hj|hj
  · have hg (k : ℕ) : (k:ℤ) ≠ j := by omega
    simp only [onInt,not_le.mpr hj,ite_false,bit,hg,mul_zero]
    exact hasSum_zero
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat,by omega⟩
  rw [onInt_nat]
  refine (hasSum_ite_eq k (w k)).congr_fun fun i => ?_
  by_cases h : i = k <;> simp [bit,h]

theorem push_signed {k : X → ℕ} {w : ℕ → ℝ} (hd : CountLaw (onInt w))
    (hp : Weight p) (he : Push p k w) :
    Push (fun a : X × X => p a.1*p a.2) (fun a => (k a.1:ℤ) - k a.2)
      (difference (onInt w)) := by
  have hi : Push p (fun x => (k x:ℤ)) (onInt w) :=
    he.trans hp (push_int (w := w))
  have g := hi.pair hp hi hp
  have g' := g.trans (hp.pair hp) (push_diff hd)
  exact g'

theorem Push.const_left {e : X → Y} {q : Y → ℝ} (h : Push p e q) {A : Type} (a : A) :
    Push p (fun x => (a,e x)) (fun z => bit (z.1 = a)*q z.2) := by
  rintro ⟨b,y⟩
  by_cases he : b = a
  · subst b
    simpa only [Prod.mk.injEq, true_and,bit_true trivial,one_mul] using h y
  simp only [Prod.mk.injEq,Ne.symm he,false_and,bit_false he,bit_false (by decide : ¬False),
    mul_zero,zero_mul]
  exact hasSum_zero

theorem Push.const_right {e : X → Y} {q : Y → ℝ} (h : Push p e q) {A : Type} (a : A) :
    Push p (fun x => (e x,a)) (fun z => q z.1 * bit (z.2 = a)) := by
  rintro ⟨y,b⟩
  by_cases he : b = a
  · subst b
    simpa only [Prod.mk.injEq, and_true,bit_true trivial,mul_one] using h y
  simp only [Prod.mk.injEq,Ne.symm he,and_false,bit_false he,bit_false (by decide : ¬False),
    mul_zero]
  exact hasSum_zero

end QXY.Ray
