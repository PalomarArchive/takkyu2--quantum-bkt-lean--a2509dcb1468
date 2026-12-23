module

public import QXY.ActiveArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The price of a shift is controlled by the maximal weight after dropping one test. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}
  {c : ℝ} {A : Op m n}

namespace Tilt

variable {t : Tilt m} {δ : ℝ}

def mass (t : Tilt m) (S : Finset (Site n)) (c : ℝ) :=
  (t.gates S).weight (kinetic m n 1) c

def Peak (t : Tilt m) (S : Finset (Site n)) (c : ℝ) :=
  ∀ T ⊆ S, t.mass T c ≤ t.mass S c

theorem heat_pos (hc : 0 ≤ c) (m n : ℕ) :
    PositiveEntries (exp (c • kinetic m n 1)) :=
  ((gen_nn (fun _ => zero_le_one) m).smul hc).heat

theorem mass_nn (t : Tilt m) (S : Finset (Site n)) (hc : 0 ≤ c) : 0 ≤ t.mass S c :=
  ((heat_pos hc m n).mul (t.gates S).input_nn).trace

theorem mass_empty (t : Tilt m) (n : ℕ) (c : ℝ) :
    t.mass (∅ : Finset (Site n)) c = (exp (c • kinetic m n 1)).trace := by
  simp only [mass,Mixer.weight,gates,Mixer.exhibit_input,notMem_empty,ite_false,tensor_one,mul_one]

theorem drop_bound (h : Sparse S) (hh : hit x a) (hx : x ∈ S) (hp : t.Peak S c) :
    (exp (c • kinetic m n 1)*((t.gates (S.erase x)).input * hop m a)).trace ≤
      cap m^2*t.mass S c := by
  rw [gates,← (gate_agree _ (erase_far h hh hx)).1]
  exact ((t.gates (S.erase x)).safe (pair_bound m (dst a) (src a)) ((full_sym m n).smul c)).trans
    (mul_le_mul_of_nonneg_left (hp _ (erase_subset x S)) (sq_nonneg _))

def tax (t : Tilt m) (δ : ℝ) (S : Finset (Site n)) (c : ℝ) (a : Arc n) :=
  let E := exp (c • kinetic m n 1)
  (1+δ)/2*((E*((t.gates S).input*hop m a)).trace+(E*(hop m a*(t.gates S).input)).trace) -
    (E*(t.gates S).pull (hop m a)).trace - δ*(E*(t.bars S).pull (live S m a)).trace

theorem tax_le (ht : t.Admissible δ) (hd : 0 ≤ δ) (h : Sparse S) (hc : 0 ≤ c)
    (hp : t.Peak S c) (a : Arc n) :
    t.tax δ S c a ≤ paid S a (δ*(24/25)*(cap m^2*t.mass S c)) := by
  by_cases he : a ∈ incident S
  · obtain ⟨x,hx,hh⟩ : ∃ x ∈ S, hit x a := by
      rcases touch_iff.mp he with hs|hd
      · exact ⟨_,hs,.inl rfl⟩
      exact ⟨_,hd,.inr rfl⟩
    have h₁ := link_trace ht h hh hx (heat_pos hc m n)
    have h₂ := mul_le_mul_of_nonneg_left (drop_bound h hh hx hp)
      (show 0 ≤ δ*(24/25) by positivity)
    rw [tax,paid,ite_eq_left he,bars_live]
    simp only [live,he,ite_true,mul_zero,trace_zero,sub_zero]
    linarith
  rw [tax,paid,ite_eq_right he,bars_live,live,ite_eq_right he,gates,
    ← (gate_agree t.active he).1,← (gate_agree t.active he).2]
  exact le_of_eq (by ring)

theorem tax_total (t : Tilt m) (δ : ℝ) (S : Finset (Site n)) (c : ℝ) :
    (t.gates S).loss (kinetic m n 1) (kinetic m n 1) c +
      δ*(t.bars S).loss (kinetic m n 1) (reduced S m) c =
      ∑ a, t.tax δ S c a := by
  let E := exp (c • kinetic m n 1)
  have ht : E.IsSymm := by
    rw [IsSymm,← Matrix.exp_transpose,transpose_smul,(full_sym m n).eq]
  have he : (E*(kinetic m n 1*(t.gates S).input)).trace =
      (E*((t.gates S).input * kinetic m n 1)).trace := by
    rw [← trace_transpose,transpose_mul,transpose_mul,ht.eq,(full_sym m n).eq,(t.gate_sym S).eq,
      trace_mul_comm]
  rw [show ∑ a, t.tax δ S c a =
      (1+δ)/2*((E*((t.gates S).input*kinetic m n 1)).trace +
        (E*(kinetic m n 1*(t.gates S).input)).trace) -
      (E*(t.gates S).pull (kinetic m n 1)).trace - δ*(E*(t.bars S).pull (reduced S m)).trace by
        simp only [tax,E,full_sum,reduced,Mixer.pull_sum,Finset.mul_sum,Finset.sum_mul,
          trace_sum,sum_sub_distrib]
        rw [← sum_add_distrib,Finset.mul_sum],he,Mixer.loss,Mixer.loss,gate_input]
  unfold E; ring

theorem upper (ht : t.Admissible δ) (hd : 0 ≤ δ) (h : Sparse S) (hc : 0 ≤ c)
    (hp : t.Peak S c) :
    (t.gates S).loss (kinetic m n 1) (kinetic m n 1) c +
      δ*(t.bars S).loss (kinetic m n 1) (reduced S m) c ≤
      (8*S.card:ℝ)*(δ*(24/25)*(cap m^2*t.mass S c)) := by
  rw [tax_total]
  exact (sum_le_sum fun a _ => tax_le ht hd h hc hp a).trans_eq (paid_sum h _)

end Tilt

end QXY.Polar
