module

public import QXY.RollMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nonnegative finite measures on discrete spaces and their finite tensor products. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {X Y : Type} {p : X → ℝ} {q : Y → ℝ}

structure Weight (p : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  sum : Summable p

theorem Weight.test (h : Weight p) {f : X → ℝ} {b : ℝ} (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ b) : Weight (fun x => p x * f x) :=
  ⟨fun x => mul_nonneg (h.nn x) (hf x),
   Summable.of_nonneg_of_le (fun x => mul_nonneg (h.nn x) (hf x))
    (fun x => mul_le_mul_of_nonneg_left (hb x) (h.nn x)) (h.sum.mul_right b)⟩

theorem Weight.mask (h : Weight p) (P : X → Prop) :
    Weight (fun x => p x * bit (P x)) := h.test (fun _ => bit_nn _) (fun _ => bit_le _)

theorem Weight.pair (h : Weight p) (k : Weight q) :
    Weight (fun w : X × Y => p w.1 * q w.2) :=
  ⟨fun _ => mul_nonneg (h.nn _) (k.nn _),h.sum.mul_of_nonneg k.sum h.nn k.nn⟩

theorem series_product {I : Type} [inst : Fintype I] {D : I → Type}
    {w : (i : I) → D i → ℝ} {v : I → ℝ} (h : ∀ i, HasSum (w i) (v i))
    (hn : ∀ i x, 0 ≤ w i x) :
    HasSum (fun x : (i : I) → D i => ∏ i, w i (x i)) (∏ i, v i) := by
  revert D w v
  refine Fintype.induction_empty_option (P := fun I _ =>
    ∀ {D : I → Type} {w : (i : I) → D i → ℝ} {v : I → ℝ},
      (∀ i, HasSum (w i) (v i)) → (∀ i x, 0 ≤ w i x) →
      HasSum (fun x : (i : I) → D i => ∏ i, w i (x i)) (∏ i, v i)) ?_ ?_ ?_ I
  · intro A B _ e ih D w v h hn
    let _ := Fintype.ofEquiv B e.symm
    have h₁ := ih (D := fun a => D (e a)) (w := fun a => w (e a))
      (v := fun a => v (e a)) (fun a => h _) (fun a x => hn _ x)
    rw [← e.prod_comp v]
    apply (Equiv.piCongrLeft D e).hasSum_iff.mp
    refine h₁.congr_fun fun x => ?_
    change ∏ i : B, w i ((Equiv.piCongrLeft D e x) i) = _
    rw [← e.prod_comp (fun i => w i ((Equiv.piCongrLeft D e x) i))]
    simp
  · intro D w v h hn
    simp
  · intro A _ ih D w v h hn
    have h₁ := ih (D := fun a => D (some a)) (w := fun a => w (some a))
      (v := fun a => v (some a)) (fun a => h _) (fun a x => hn _ x)
    have hs := (h none).mul h₁ ((h none).summable.mul_of_nonneg h₁.summable
      (hn _) (fun _ => prod_nonneg fun i _ => hn _ _))
    rw [Fintype.prod_option]
    apply Equiv.piOptionEquivProd.symm.hasSum_iff.mp
    refine hs.congr_fun ?_
    rintro ⟨y,x⟩
    simp [Fintype.prod_option]

theorem weight_product {I : Type} [Fintype I] {D : I → Type}
    {w : (i : I) → D i → ℝ} (h : ∀ i, Weight (w i)) :
    Weight (fun x : (i : I) → D i => ∏ i, w i (x i)) :=
  ⟨fun _ => prod_nonneg fun i _ => (h i).nn _,
   (series_product (fun i => (h i).sum.hasSum) (fun i => (h i).nn)).summable⟩

end QXY.Ray
