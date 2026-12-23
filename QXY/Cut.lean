module

public import QXY.Weighted
public import QXY.Perturb
public import QXY.Codes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Isolating any prescribed set of sites at cost exponential only in its size. -/

@[expose] public section
noncomputable section

open Classical Finset Matrix NormedSpace

namespace QXY

variable {m n : ℕ} {J β c : ℝ}

def inside (P : Finset (Site n)) (c : ℝ) (a : Arc n) :=
  if src a ∈ P ∧ dst a ∈ P then c else 0

theorem inside_nn (P : Finset (Site n)) (hc : 0 ≤ c) (a : Arc n) : 0 ≤ inside P c a := by
  unfold inside; split <;> simp [hc]

theorem inside_le (P : Finset (Site n)) (hc : 0 ≤ c) (a : Arc n) : inside P c a ≤ c := by
  unfold inside; split <;> simp [hc]

theorem inside_rev (P : Finset (Site n)) (c : ℝ) (a : Arc n) :
    inside P c (rev a) = inside P c a := by simp [inside,and_comm]

theorem wave_supported (P : Finset (Site n)) (m : ℕ) (c : ℝ) (i : Bool) (θ : ℝ) :
    wave m (inside P c) i θ ∈ supportSpace (· ∈ P) (Digit m) ℂ := by
  apply Submodule.sum_mem
  intro a _
  rw [inside, angleHop]
  split
  · next h =>
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (hop_supported (P := (· ∈ P)) m h.1 h.2))
  · simp

theorem gen_supported (P : Finset (Site n)) (m : ℕ) (c : ℝ) :
    gen m n (inside P c) ∈ supportSpace (· ∈ P) (Digit m) ℝ := by
  apply Submodule.sum_mem
  intro a _
  rw [inside]
  split
  · next h => exact Submodule.smul_mem _ _ (real_hop_supported (P := (· ∈ P)) m h.1 h.2)
  · simp

def decouple (P : Finset (Site n)) (c : ℝ) (a : Arc n) := inside P c a + inside Pᶜ c a

theorem decouple_le (P : Finset (Site n)) (hc : 0 ≤ c) (a : Arc n) : decouple P c a ≤ c := by
  rw [decouple, inside, inside]
  simp only [mem_compl]
  split_ifs <;> simp [hc]; tauto

theorem decouple_value (P : Finset (Site n)) (c : ℝ) (m : ℕ) (i : Bool) (θ : ℝ) :
    value m (decouple P c) i θ * (Fintype.card (State m n) : ℝ) =
      value m (inside P c) i θ * value m (inside Pᶜ c) i θ := by
  have hs (a : Arc n) : decouple P c (rev a) = decouple P c a := by
    rw [decouple, decouple, inside_rev, inside_rev]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, value_complex _ hs, Complex.ofReal_natCast,
    value_complex _ (inside_rev _ _), value_complex _ (inside_rev _ _)]
  have e : wave m (decouple P c) i θ =
      wave m (inside P c) i θ + wave m (inside Pᶜ c) i θ := by
    simp only [wave, decouple, Complex.ofReal_add, add_smul, sum_add_distrib]
  rw [e]
  exact split_trace (fun x => by simp; tauto) (wave_supported P m c i θ)
    (wave_supported Pᶜ m c i θ)

theorem cut_deficit (P : Finset (Site n)) (hc : 0 ≤ c) (m : ℕ) (i : Bool) :
    deficit m (inside P c) i * (exp (gen m n (inside Pᶜ c))).trace ≤
      deficit m (fun _ : Arc n => c) i * (Fintype.card (State m n) : ℝ) := by
  have hle := deficit_mono m
    (fun a => add_nonneg (inside_nn P hc a) (inside_nn Pᶜ hc a)) (decouple_le P hc) i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
  change _ ≤ deficit m (decouple P c) i * _
  rw [← value_zero m _ i, deficit, deficit, sub_mul, sub_mul, decouple_value, decouple_value]
  refine sub_le_sub le_rfl (mul_le_mul_of_nonneg_left ?_ (value_pos _ (inside_rev _ _) _ _).le)
  exact sub_nonneg.mp (deficit_nn _ (inside_nn Pᶜ hc) i)

def incident (P : Finset (Site n)) : Finset (Arc n) :=
  univ.filter (fun a => src a ∈ P ∨ dst a ∈ P)

theorem incident_card (P : Finset (Site n)) : (incident P).card ≤ 8 * P.card := by
  let d := P ×ˢ (univ : Finset (Bool × Bool × Bool))
  let f (p : Site n × Bool × Bool × Bool) :=
    if p.2.1 then rev (chooseArc p.1 p.2.2) else chooseArc p.1 p.2.2
  have h : incident P ⊆ d.image f := by
    intro a ha
    rcases (mem_filter.mp ha).2 with h|h
    · exact mem_image.mpr ⟨(src a,false,a.1.2,a.2),mem_product.mpr ⟨h,mem_univ _⟩, choose_src _⟩
    · refine mem_image.mpr ⟨(src (rev a),true,(rev a).1.2,(rev a).2),
        mem_product.mpr ⟨by simpa using h,mem_univ _⟩,?_⟩
      simp only [f, ite_true, choose_src, rev_rev]
  refine ((card_le_card h).trans card_image_le).trans_eq ?_
  unfold d
  rw [card_product, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
  ring

theorem deletion_cost (hJ : 0 ≤ J) (hβ : 0 ≤ β) (m : ℕ) (P : Finset (Site n)) :
    Z m n J β ≤ Real.exp (8 * P.card * (β*J) * cap m ^ 2) *
      (exp (gen m n (inside Pᶜ (β*J)))).trace := by
  let w (a : Arc n) := β*J - inside Pᶜ (β*J) a
  have hc := mul_nonneg hβ hJ
  have hw (a : Arc n) : 0 ≤ w a := sub_nonneg.mpr (inside_le _ hc _)
  have hrev (a : Arc n) : w (rev a) = w a := by simp [w, inside_rev]
  have hsum : ∑ a, w a ≤ 8 * P.card * (β*J) := by
    have he (a : Arc n) : w a = if a ∈ incident P then β*J else 0 := by
      simp only [incident, mem_filter, mem_univ, true_and, w, inside, mem_compl]
      by_cases h : src a ∈ P <;> by_cases k : dst a ∈ P <;> simp [h,k]
    simp_rw [he]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast incident_card P) hc
  have hB := (gen_bound m hw).mono (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
  have h := pressure_cost (gen_symm m (inside_rev Pᶜ (β*J))) (gen_symm m hrev) hB
  rw [← gen_add] at h
  simpa only [w, add_sub_cancel, add_sub_cancel_left, Z, heat_eq] using! h

end QXY
