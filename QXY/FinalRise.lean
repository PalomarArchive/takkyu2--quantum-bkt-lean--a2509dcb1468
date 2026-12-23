module

public import QXY.PushForward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When no cluster remains a unit ramp, corrected at every previous scale, certifies winding. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}
variable {M : Ground n} {U V : Device} {E K : ℝ} {t : Chance} {P : Finset (Site n) → ℝ}
variable {G : Rules}
variable {a u a' u' w g E' K' : ℝ} {H : ℕ} {C : Ground n → Prop}

def incline (n : ℕ) (x : Plane) : ℝ := x.2/ (side n:ℝ)

theorem incline_rises (n : ℕ) : Lifted n 1 (incline n) := by
  intro x y _
  simp [incline,add_div]

theorem incline_slope (n : ℕ) : Slope (incline n) (1/side n) := by
  apply slope_of_local
  intro x y h
  rw [incline,incline,← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (side n:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show |x.2-y.2| ≤ 1 by unfold sep at h; rw [abs_le]; omega)

theorem incline_ready (n : ℕ) : Usable n (incline n) :=
  ⟨fun x => (ration_int x.2).div (ration_nat _),⟨1,incline_rises n⟩,
    _,by positivity,incline_slope n⟩

theorem incline_cost (n : ℕ) : energy (curl n (incline n)) ≤ 2 := by
  refine (energy_cost _ (s:=univ) (fun _ _ => mem_univ _)
    (fun q => near_cost (incline_slope n) (by positivity) (dual_ends q).1)).trans ?_
  rw [card_univ,card_bond]
  have hn : 0 < (side n : ℝ) := by unfold side; positivity
  push_cast
  field_simp
  norm_num

def Funds (C : Ground n → Prop) (g : ℝ) (k r D : ℕ) (E K a u : ℝ) :=
  ∃ P : Finset (Label n) → ℝ, (∀ X, 0 ≤ P X ∧ P X ≤ 1) ∧
    (∀ Q, Joint Q (tariff a u) → g/2 ≤ Q P) ∧
    ∀ M, C M → ∀ U, Control n D E K U → ∀ s, Shift k s →
      ∀ X, Plan M U (coverPins s X r) (P X)

theorem empty_price (Q : Mean (Finset (Label n))) (hQ : Joint Q (tariff a u))
    (hs : (side n:ℝ)^2*(a+u) ≤ 1/2) : 1/2 ≤ Q (fun X => bit (X = ∅)) := by
  have hm (X : Finset (Label n)) : 1-bit (X = ∅) ≤ ∑ y : Label n, bit (y ∈ X) := by
    by_cases h : X = ∅
    · rw [bit_true h,sub_self]
      exact sum_nonneg fun _ _ => bit_nn _
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr h
    rw [bit_false h,sub_zero]
    exact (bit_true hy).symm.le.trans (single_le_sum (f:=fun y => bit (y ∈ X))
      (fun _ _ => bit_nn _) (mem_univ y))
  have hh := Q.mono hm
  rw [Q.sub,Q.const,Q.total (fun y X => bit (y ∈ X))] at hh
  have h₁ (y : Label n) : Q (fun X => bit (y ∈ X)) ≤ tariff a u y := by simpa using hQ {y}
  have ht := hh.trans (sum_le_sum fun y _ => h₁ y)
  rw [Fintype.sum_sum_type] at ht
  simp only [tariff,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,card_site,nsmul_eq_mul,
    Nat.cast_pow] at ht
  linarith

theorem final_funds (hg : 0 ≤ g) (he : g ≤ 1) (hm : ∀ M, C M → Ends M g)
    (hh : E ≤ 9) (hs : (side n:ℝ)^2*(a+u) ≤ 1/2) : Funds C g k r D E K a u := by
  refine ⟨fun X => g * bit (X = ∅),fun X => ⟨mul_nonneg hg (bit_nn _),
    (mul_le_of_le_one_right hg (bit_le _)).trans he⟩,?_,?_⟩
  · intro Q hQ
    rw [Q.scale]
    linarith only [mul_le_mul_of_nonneg_left (empty_price Q hQ hs) hg]
  intro M hM U hu s _ X
  dsimp only
  by_cases hx : X = ∅
  · rw [bit_true hx,mul_one,hx]
    refine ⟨{incline n},?_,?_⟩
    · simpa [coverPins,pins] using incline_ready n
    intro v hv h
    have ht := hu.rise (incline_ready n) (incline_rises n)
    refine hm M hM _ ?_ ?_ v hv (h _ (mem_singleton_self _))
    · rw [flux_curl ht,Int.cast_one]
    exact (hu.cost (incline_ready n)).trans
      ((mul_le_mul_of_nonneg_left (incline_cost n) hu.ene).trans (by linarith))
  rw [bit_false hx,mul_zero]
  exact Plan.none ..

end QXY.Cluster
