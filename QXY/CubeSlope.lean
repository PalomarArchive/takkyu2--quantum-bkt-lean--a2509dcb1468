module

public import QXY.BoundsAt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolation of a signed partition sum while one variable is fixed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {I : Type} {S : Finset I} {a b y M : ℝ} {h f g : Finset I → ℝ}

variable {T B : Finset I} {u v z l r : ℝ} {i j : I}

open Real

def bol (f : Finset I → ℝ) (A : Finset I) := exp (f A)

def Sound (S : Finset I) (u y : ℝ) (f : Finset I → ℝ) :=
  0 < Zp u f S ∧ interval S y (Zp u f S) (select (-u) f S)

theorem log_pair {F G : ℝ → ℝ} (h : ∀ x ∈ Set.Icc (0:ℝ) 1,
    0 < F x ∧ HasDerivAt F (G x) x ∧ F x*l ≤ G x ∧ G x ≤ F x*r) :
    exp l * F 0 ≤ F 1 ∧ F 1 ≤ exp r * F 0 := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun t => log (F t)) (G x / F x) x :=
    (h x hx).2.1.log (h x hx).1.ne'
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun t => log (F t))
    (fun t => G t/F t) zero_lt_one (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  obtain ⟨hp,_,ha,hb⟩ := h x (Set.Ioo_subset_Icc_self hx)
  rw [sub_zero,div_one] at he
  have h₀ := (h 0 (by simp)).1
  have h₁ := (h 1 (by simp)).1
  rw [← log_div h₁.ne' h₀.ne'] at he
  rw [← le_div_iff₀ h₀,← div_le_iff₀ h₀,← log_le_log_iff (exp_pos _) (div_pos h₁ h₀),
    ← log_le_log_iff (div_pos h₁ h₀) (exp_pos _),log_exp,log_exp,← he]
  rw [le_div_iff₀ hp,div_le_iff₀ hp,mul_comm l,mul_comm r]
  exact ⟨ha,hb⟩

theorem along_side (hf : Inspected S y l r (deltaOn f i))
    (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, Sound S u y (bol (mix t f (fun B => f (insert i B))))) :
    exp l * Zp u (bol f) S ≤ Zp u (fun B => bol f (insert i B)) S ∧
    Zp u (fun B => bol f (insert i B)) S ≤ exp r * Zp u (bol f) S := by
  let e := fun (v : ℝ) => bol (mix v f (fun B => f (insert i B)))
  let F := fun v => Zp u (e v) S
  let G := fun v => ∑ A ∈ S.powerset, select (-u) (e v) S A * deltaOn f i A
  have h₀ : e 0 = bol f := funext fun A => by simp [e,bol,mix]
  have h₁ : e 1 = fun B => bol f (insert i B) := funext fun A => by simp [e,bol,mix]
  rw [← h₁,← h₀]
  refine log_pair (F := F) (G := G) (fun v hv => ⟨(hp v hv).1,?_,
    hf (hp v hv).1.le (hp v hv).2⟩)
  refine HasDerivAt.fun_sum (A := fun A v => select (-u) (e v) S A)
    (A' := fun A => select (-u) (e v) S A * deltaOn f i A) fun A _ => ?_
  have he : HasDerivAt (fun v => mix v f (fun B => f (insert i B)) A) (deltaOn f i A) v := by
    convert (((hasDerivAt_id' v).const_sub 1).mul_const (f A)).add
      ((hasDerivAt_id' v).mul_const (f (insert i A))) using 1
    · rfl
    unfold deltaOn; ring
  simpa only [select,e,bol,mul_assoc] using he.exp.const_mul ((-u)^(S.card-A.card))

end QXY.Mark
