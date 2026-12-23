module

public import QXY.Surplus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At an incident bond exactly one tensor factor is changed by deleting the tested site. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}
  {c : ℝ} {A : Op m n}

namespace Tilt

variable {t : Tilt m} {δ : ℝ}

def around (t : Tilt m) (S : Finset (Site n)) (a : Arc n) (y : Site n) :=
  if y ∈ S then t.active.input else localHop m y a

def outside (t : Tilt m) (S : Finset (Site n)) (a : Arc n) (x : Site n) (σ τ : State m n) :=
  ∏ y ∈ univ.erase x, t.around S a y (σ y) (τ y)

theorem outside_nn (t : Tilt m) (S : Finset (Site n)) (a : Arc n) (x : Site n) (σ τ : State m n) :
    0 ≤ t.outside S a x σ τ :=
  prod_nonneg fun y _ => by
    rw [around]; split
    · exact t.active.input_nn _ _
    exact local_nn ..

theorem factor {W : Site n → LocalOp m} (he : ∀ y : Site n, y ≠ x → W y = t.around S a y) :
    tensor W σ τ = W x (σ x) (τ x) * t.outside S a x σ τ := by
  rw [tensor,Matrix.of_apply,← mul_prod_erase _ _ (mem_univ x)]
  exact congrArg (_ * ·) (prod_congr rfl fun y hy => by rw [he y (mem_erase.mp hy).1])

theorem link (ht : t.Admissible δ) (h : Sparse S) (hh : hit x a) (hx : x ∈ S)
    (σ τ : State m n) :
    (1+δ)/2 * (((t.gates S).input * hop m a) σ τ +
      (hop m a * (t.gates S).input) σ τ) ≤
      (t.gates S).pull (hop m a) σ τ + δ*(24/25)*((t.gates (S.erase x)).input * hop m a) σ τ := by
  have hfar (y : Site n) (hy : y ≠ x) (hs : y ∈ S) : localHop m y a = 1 := by
    have he := erase_far h hh hx
    rw [touch_iff,not_or] at he
    have hk := mem_erase.mpr ⟨hy,hs⟩
    exact local_away m y a (fun e => he.2 (e ▸ hk)) (fun e => he.1 (e ▸ hk))
  rw [gates,gates,hop_tensor,Mixer.exhibit_input,Mixer.exhibit_input,Mixer.exhibit_pull,
    tensor_mul,tensor_mul,tensor_mul]
  rw [factor (t:=t) (x:=x) (S:=S) (a:=a) ?_,factor (t:=t) (x:=x) (S:=S) (a:=a) ?_,
    factor (t:=t) (x:=x) (S:=S) (a:=a) ?_,factor (t:=t) (x:=x) (S:=S) (a:=a) ?_]
  · simp only [hx,ite_true,notMem_erase,ite_false,one_mul,← add_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (one_end ht hh _ _) (outside_nn ..)
  all_goals
    intro y hy
    by_cases hs : y ∈ S
    · simp [hs,hy,hfar y hy hs,around,Mixer.input]
    simp [hs,hy,around]

theorem link_trace (ht : t.Admissible δ) (h : Sparse S) (hh : hit x a) (hx : x ∈ S)
    (ha : PositiveEntries A) :
    (1+δ)/2 * ((A*((t.gates S).input * hop m a)).trace +
      (A*(hop m a * (t.gates S).input)).trace) ≤
      (A*(t.gates S).pull (hop m a)).trace +
      δ*(24/25)*(A*((t.gates (S.erase x)).input * hop m a)).trace := by
  have he := nonnegative_trace (B := ((1+δ)/2) •
    ((t.gates S).input * hop m a+hop m a * (t.gates S).input))
    (C := (t.gates S).pull (hop m a)+ (δ*(24/25)) •
      ((t.gates (S.erase x)).input * hop m a)) ha (link ht h hh hx)
  simpa only [Matrix.mul_smul,mul_add,trace_smul,trace_add,smul_eq_mul] using he

end Tilt

end QXY.Polar
