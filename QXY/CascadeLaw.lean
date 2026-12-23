module

public import QXY.CascadeMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A probability vector may assign zero mass to any number of entries. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}

theorem avg_congr (h : ∀ i ∈ S, f i = g i) : avg S w f = avg S w g :=
  sum_congr rfl fun i hi => congrArg (w i * ·) (h i hi)

theorem avg_comm {J : Type} (S : Finset I) (w : I → ℝ) (T : Finset J)
    (u : J → ℝ) (f : I → J → ℝ) :
    avg S w (fun i => avg T u (f i)) =
      avg T u (fun j => avg S w (fun i => f i j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem draws_mono {F G : List I → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (h : ∀ L : List I, (∀ i ∈ L, i ∈ S) → F L ≤ G L) : draws S w m F ≤ draws S w m G := by
  induction m generalizing F G with
  | zero => exact h [] (by simp)
  | succ m ih =>
    rw [draws,draws]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih ?_) (hw i hi)
    exact fun L hL => h (i::L) (by simp [hi]; exact hL)

theorem draws_nn {F : List I → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (h : ∀ L, 0 ≤ F L) :
    0 ≤ draws S w m F := by
  induction m generalizing F with
  | zero => exact h []
  | succ m ih =>
    rw [draws]
    exact sum_nonneg fun i hi => mul_nonneg (hw _ hi) (ih fun _ => h _)

structure ChanceVec (S : Finset I) (w : I → ℝ) : Prop where
  nn : ∀ i ∈ S, 0 ≤ w i
  sum : ∑ i ∈ S, w i = 1

namespace ChanceVec
variable (p : ChanceVec S w)
include p

theorem constant (a : ℝ) : avg S w (fun _ => a) = a := by
  rw [avg,← sum_mul,p.sum,one_mul]

theorem same (a : ℝ) (m : ℕ) : draws S w m (fun _ => a) = a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [draws]
    simp only [ih,p.constant]

theorem mono (h : ∀ i ∈ S, f i ≤ g i) : avg S w f ≤ avg S w g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (p.nn i hi)

theorem upper (h : ∀ i ∈ S, f i ≤ x) : avg S w f ≤ x :=
  (p.mono h).trans_eq (p.constant x)

theorem lower (h : ∀ i ∈ S, x ≤ f i) : x ≤ avg S w f :=
  (p.constant x).symm.trans_le (p.mono h)

theorem abs (h : ∀ i ∈ S, |f i| ≤ x) : |avg S w f| ≤ x := by
  exact abs_le.mpr ⟨p.lower (fun i hi => (abs_le.mp (h i hi)).1),p.upper
    (fun i hi => (abs_le.mp (h i hi)).2)⟩

theorem one (hi : i ∈ S) : w i ≤ 1 :=
  (single_le_sum p.nn hi).trans_eq p.sum

end ChanceVec

end QXY.Cascade
