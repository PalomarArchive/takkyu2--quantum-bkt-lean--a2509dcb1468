module

public import QXY.ReadExtend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare opposite faces by integrating a normalized signed average. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}


theorem normalized_side
    (hp : ∀ v ∈ Set.Icc (0:ℝ) 1, rel T u (Mark.mix v φ ψ) w r)
    (hk : ∀ q, Reads T q w r 1 →
      L ≤ avg T.powerset q (fun A => ψ A-φ A) ∧ avg T.powerset q (fun A => ψ A-φ A) ≤ U) :
    exp L * Zp u (bol φ) T ≤ Zp u (bol ψ) T ∧
    Zp u (bol ψ) T ≤ exp U * Zp u (bol φ) T := by
  let g (v) := bol (Mark.mix v φ ψ)
  let P (v) := Zp u (g v) T
  let K (v) := avg T.powerset (select (-u) (g v) T) (fun A => ψ A-φ A)
  have ha : g 0 = bol φ := by ext; simp [g,bol,Mark.mix]
  have hb : g 1 = bol ψ := by ext; simp [g,bol,Mark.mix]
  rw [← ha,← hb]
  apply log_pair (F:=P) (G:=K)
  intro v hv
  have h : Reads T (select (-u) (g v) T) w r (P v) := hp v hv
  refine ⟨h.pos,?_,?_⟩
  · refine HasDerivAt.fun_sum (A:=fun A s => select (-u) (g s) T A)
      (A':=fun A => select (-u) (g v) T A * (ψ A-φ A)) fun A _ => ?_
    have he : HasDerivAt (fun s => Mark.mix s φ ψ A) (ψ A-φ A) v := by
      convert (((hasDerivAt_id' v).const_sub 1).mul_const (φ A)).add
        ((hasDerivAt_id' v).mul_const (ψ A)) using 1
      · rfl
      ring
    simpa only [Mark.select,g,bol,mul_assoc] using he.exp.const_mul ((-u)^(T.card-A.card))
  have he := hk _ h.normalize
  have hh : avg T.powerset (fun A => (P v)⁻¹ * select (-u) (g v) T A) (fun A => ψ A-φ A) =
      (P v)⁻¹ * K v := by simp only [K,avg,mul_sum,mul_assoc]
  rw [hh,le_inv_mul_iff₀ h.pos,inv_mul_le_iff₀ h.pos] at he
  exact he

def chooseLetter (φ : Finset I → ℝ) (i : I) (A : Finset I) := φ (insert i A)

theorem conditioned_rel {g : Finset I → ℝ} (hi : i ∉ T) :
    coeff (insert i T) (select (-u) (bol g) (insert i T)) {i} =
      Zp u (bol (chooseLetter g i)) T := by
  have he := coeff_fix u (bol g) hi (notMem_empty i)
  rw [insert_empty_eq,coeff_zero] at he
  exact he

theorem expand_Zp (φ : Finset I → ℝ) (u : ℝ) (hi : i ∉ T) :
    Zp u (bol φ) (insert i T) = Zp u (bol (chooseLetter φ i)) T - u*Zp u (bol φ) T := by
  rw [Zp,invert_insert _ _ hi]
  simp only [Zp,neg_mul,sub_eq_add_neg,add_comm]
  rfl

end QXY.Cascade
