module

public import QXY.AffineFace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover all conditional inequalities by fixing one of the letters already present. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}

def rel (T : Finset I) (u : ℝ) (φ : Finset I → ℝ) (w : I → ℝ) (r : ℝ) :=
  Reads T (select (-u) (bol φ) T) w r (Zp u (bol φ) T)

theorem rel.weaken (h : rel T u φ w r) (hf : w ≤ f) :
    rel T u φ f r := Reads.mono h (fun _ _ => hf _) le_rfl

theorem rel_empty (u : ℝ) (φ : Finset I → ℝ) (w : I → ℝ) (r : ℝ) : rel ∅ u φ w r := by
  have hx : 0 < Zp u (bol φ) ∅ := by simp [Zp,bol,Real.exp_pos]
  refine ⟨hx,coeff_zero ..,?_,by simp,by simp⟩
  intro A ha
  rw [subset_empty.mp ha,coeff_zero]
  exact hx.le

def nearEdge (T : Finset I) (u : ℝ) (φ : Finset I → ℝ) (w : I → ℝ) (r : ℝ) :=
  ∀ i ∈ T, r * Zp u (bol φ) T ≤ coeff T (select (-u) (bol φ) T) {i} ∧
    coeff T (select (-u) (bol φ) T) {i} ≤ w i*Zp u (bol φ) T

theorem interior_read (h : nearEdge T u φ w r)
    (hfix : ∀ i ∈ T, rel (T.erase i) u (fun A => φ (insert i A)) w r)
    (ha : A ⊆ T) (hj : j ∈ T) (he : j ∉ A) :
    r * coeff T (select (-u) (bol φ) T) A ≤ coeff T (select (-u) (bol φ) T) (insert j A) ∧
    coeff T (select (-u) (bol φ) T) (insert j A) ≤ w j * coeff T (select (-u) (bol φ) T) A := by
  rcases A.eq_empty_or_nonempty with hz|⟨i,hi⟩
  · subst A
    rw [coeff_zero,insert_empty_eq]
    exact h j hj
  have ht := ha hi
  have hn : j ≠ i := by rintro rfl; exact he hi
  have hu := mem_erase.mpr ⟨hn,hj⟩
  have hc := hfix i ht
  unfold rel at hc
  have hp : A.erase i ⊆ T.erase i := erase_subset_erase _ ha
  have hw : j ∉ A.erase i := mt (fun ha => (mem_erase.mp ha).2) he
  have h₁ := coeff_fix u (bol φ) (notMem_erase i T) (notMem_erase i A)
  have h₂ := coeff_fix u (bol φ) (notMem_erase i T)
    (show i ∉ insert j (A.erase i) by simp [hn.symm])
  rw [insert_erase ht,insert_erase hi] at h₁
  rw [insert_erase ht,insert_comm,insert_erase hi] at h₂
  rw [h₁,h₂]
  exact ⟨hc.lo _ hp _ hu hw,hc.high _ hp _ hu hw⟩

theorem extend_read (hp : 0 < Zp u (bol φ) T) (h : nearEdge T u φ w r)
    (hfix : ∀ i ∈ T, rel (T.erase i) u (fun A => φ (insert i A)) w r) :
    rel T u φ w r := by
  refine ⟨hp,coeff_zero ..,?_,fun _ ha _ hj he => (interior_read h hfix ha hj he).1,
    fun _ ha _ hj he => (interior_read h hfix ha hj he).2⟩
  intro A ha
  rcases A.eq_empty_or_nonempty with hz|⟨i,hi⟩
  · subst A
    rw [coeff_zero]
    exact hp.le
  have ht := ha hi
  have h₁ := coeff_fix u (bol φ) (notMem_erase i T) (notMem_erase i A)
  rw [insert_erase ht,insert_erase hi] at h₁
  rw [h₁]
  exact Reads.nn (hfix i ht) _ (erase_subset_erase _ ha)

end QXY.Cascade
