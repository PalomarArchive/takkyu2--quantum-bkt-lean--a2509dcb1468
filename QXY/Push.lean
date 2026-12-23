module

public import QXY.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pushforwards of nonnegative weights, with a change of variables for bounded tests. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {X Y Z : Type} {p : X → ℝ} {q : Y → ℝ} {r : Z → ℝ}
  {e : X → Y} {f : Y → Z}

def Push (p : X → ℝ) (e : X → Y) (q : Y → ℝ) :=
  ∀ y, HasSum (fun x => p x * bit (e x = y)) (q y)

theorem shift_series {v : ℝ} (hp : HasSum p v) (h : Push p e q) : HasSum q v := by
  refine (hp.tsum_fiberwise e).congr_fun fun y => ?_
  rw [_root_.tsum_subtype,← (h y).tsum_eq]
  refine tsum_congr fun x => ?_
  by_cases he : e x = y <;> simp [bit,Set.indicator,he]

theorem Push.weight (h : Push p e q) (hp : Weight p) : Weight q := by
  refine ⟨fun y => ?_,(shift_series hp.sum.hasSum h).summable⟩
  rw [← (h y).tsum_eq]
  exact tsum_nonneg fun x => mul_nonneg (hp.nn x) (bit_nn _)

theorem Push.test (h : Push p e q) (g : Y → ℝ) :
    Push (fun x => p x * g (e x)) e (fun y => q y * g y) := by
  intro y
  refine ((h y).mul_right (g y)).congr_fun fun x => ?_
  by_cases hx : e x = y <;> simp [bit,hx]

theorem Push.integrate (h : Push p e q) {g : Y → ℝ} (hs : Summable fun x => p x * g (e x)) :
    (∑' x, p x * g (e x)) = ∑' y, q y * g y :=
  (shift_series hs.hasSum (h.test g)).tsum_eq.symm

theorem Push.trans (h : Push p e q) (hp : Weight p) (k : Push q f r) :
    Push p (fun x => f (e x)) r := by
  intro z
  have ht := hp.mask (fun x => f (e x) = z)
  rw [← (k z).tsum_eq,← h.integrate (g := fun y => bit (f y = z)) ht.sum]
  exact ht.sum.hasSum

theorem push_equiv (e : X ≃ Y) (hp : ∀ x, p x = q (e x)) : Push p e q := by
  intro y
  have h := hasSum_ite_eq y (q y)
  refine ((e.hasSum_iff).mpr h).congr_fun fun x => ?_
  by_cases he : e x = y
  · simp [hp,he,bit]
  simp [bit,he]

theorem push_id (p : X → ℝ) : Push p id p :=
  push_equiv (Equiv.refl X) fun _ => rfl

theorem Push.pair {U V : Type} {s : U → ℝ} {g : U → V} {t : V → ℝ}
    (h : Push p e q) (hp : Weight p) (k : Push s g t) (hs : Weight s) :
    Push (fun v : X × U => p v.1*s v.2) (fun v => (e v.1,g v.2))
      (fun z => q z.1*t z.2) := by
  rintro ⟨y,u⟩
  have hh := (hp.mask (fun x => e x = y)).pair (hs.mask (fun v => g v = u))
  refine ((h y).mul (k u) hh.sum).congr_fun ?_
  rintro ⟨x,v⟩
  rw [Prod.mk.injEq,bit_and]
  ring

theorem bit_all {I : Type} [Fintype I] (P : I → Prop) :
    bit (∀ i, P i) = ∏ i, bit (P i) := by
  by_cases h : ∀ i, P i
  · simp [bit,h]
  rw [bit_false h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (bit_false hi)).symm

theorem push_product {I : Type} [Fintype I] {D E : I → Type}
    {p : (i : I) → D i → ℝ} {q : (i : I) → E i → ℝ} {e : (i : I) → D i → E i}
    (hp : ∀ i, Weight (p i)) (h : ∀ i, Push (p i) (e i) (q i)) :
    Push (fun x : (i : I) → D i => ∏ i, p i (x i))
      (fun x i => e i (x i)) (fun y => ∏ i, q i (y i)) := by
  intro y
  refine (series_product (fun i => h i (y i))
    (fun i x => mul_nonneg ((hp i).nn x) (bit_nn _))).congr_fun fun x => ?_
  rw [funext_iff,bit_all,prod_mul_distrib]

end QXY.Ray
