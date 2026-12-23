module

public import QXY.Far
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Crossing a box boundary costs one near factor and one far factor. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {n m k a : ℕ} {c B M r s : ℝ}

def squareField (k : ℕ) (x : Site n) : ℝ := if R x ≤ k then 1 else 0

theorem field_small (k : ℕ) (e : Bond n) : |bondGrad (squareField k) e| ≤ 1 := by
  rw [bondGrad,squareField,squareField]
  split_ifs <;> norm_num

theorem field_cuts {e : Bond n} (h : bondGrad (squareField k) e ≠ 0) :
    cuts k (R e.1) (R (tip e)) := by
  unfold bondGrad squareField at h
  unfold cuts
  split_ifs at h <;> first | exact (h (sub_self _)).elim | omega

theorem field_size (n k : ℕ) :
    supportSize (n := n) (bondGrad (squareField k)) ≤ 16 * (k+1) := by
  let s := univ.filter fun e : Bond n => bondGrad (squareField k) e ≠ 0
  have he : s.image (fun e => (e,false)) ⊆ boundary n k := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,field_cuts (mem_filter.mp he).2⟩
  have h := (card_le_card he).trans (boundary_card n k)
  rw [card_image_of_injective _ (fun e f h => congrArg Prod.fst h)] at h
  change s.card ≤ _
  omega

theorem field_shell {e : Bond n} (h : bondGrad (squareField k) e ≠ 0)
    (z : Site n) (hz : z = e.1 ∨ z = tip e) : k ≤ R z ∧ R z ≤ k+1 := by
  have hf := field_cuts h
  have ht := R_step e.1 e.2
  change R (tip e) ≤ _ ∧ _ ≤ R (tip e) + 1 at ht
  unfold cuts at hf
  rcases hz with rfl|rfl <;> omega

def RimBound (m n : ℕ) (c : ℝ) (k : ℕ) (B : ℝ) :=
  ∀ x : Site n, k ≤ R x → R x ≤ k+1 → equalCorr m c 0 x ≤ B

theorem shell_pair (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : r+s = c)
    (hb : RimBound m n c k B) (hf : Far m n c a M)
    {y : Site n} (hy : a+(k+1) ≤ R y) {e : Bond n} (he : bondGrad (squareField k) e ≠ 0) :
    |timeTrace r s (current m (tip e) e.1) (sx m y * sr m 0)| ≤
      timeCost m c * M * (timeCost m c * B) * part m n c := by
  rw [time_cycle]
  have hx (z : Site n) (hz : z = e.1 ∨ z = tip e) : corr m s r 0 z ≤ timeCost m c * B := by
    obtain ⟨hu,hv⟩ := field_shell he z hz
    refine (time_le_equal hs hr m 0 z).trans ?_
    rw [add_comm s,ht]
    exact mul_le_mul_of_nonneg_left (hb z hu hv) (timeCost_pos ..).le
  have hw (z : Site n) (hz : z = e.1 ∨ z = tip e) : corr m s r y z ≤ timeCost m c * M := by
    rw [corr_rev]
    apply hf.time hr hs ht
    have h₁ := (field_shell he z hz).2
    have h₂ := R_triangle (y-z) z
    rw [sub_add_cancel] at h₂
    omega
  simpa only [add_comm s r,ht] using xr_current hs hr (tip_ne e)
    (hw _ (.inr rfl)) (hw _ (.inl rfl)) (hx _ (.inr rfl)) (hx _ (.inl rfl))

theorem far_step (hc : 0 ≤ c) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : RimBound m n c k B) (hf : Far m n c a M) :
    Far m n c (a+(k+1)) (16*c*timeCost m c^2 * (k+1:ℝ) * B * M) := by
  intro y hy
  let N := timeCost m c * M * (timeCost m c * B) * part m n c
  have hn : 0 ≤ N := by unfold N; have := timeCost_pos m c; have := part_pos m n c; positivity
  have h₁ : |response c (force m c (bondGrad (squareField k))) (sx m y * sr m 0)| ≤
      c * (supportSize (n := n) (bondGrad (squareField k)) * N) := by
    apply response_bound hc
    intro r s hr hs ht
    rw [time_cycle]
    refine force_bound hc (sx m y * sr m 0) (bondGrad (squareField k)) (field_small k) ?_
    intro e he
    rw [time_cycle]
    exact shell_pair hr hs ht hb hf hy he
  have h₀ : squareField k (0:Site n) = 1 := by simp [squareField,R_zero]
  have he : squareField k y = 0 := ite_eq_right (by omega)
  rw [ward c m h₀ he,abs_neg] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (supportSize (n := n) (bondGrad (squareField k)):ℝ) ≤ 16*(k+1:ℝ) by
      exact_mod_cast field_size n k) hn) hc
  rw [show equalCorr m c 0 y = equalCorr m c y 0 from corr_symm m c 0 0 y]
  apply le_of_mul_le_mul_right _ (part_pos m n c)
  refine ((le_abs_self _).trans (h₁.trans h₂)).trans_eq ?_
  unfold N
  ring

end QXY
