module

public import QXY.Linked

/-! A basis criterion for nonnegative traces of physical two-copy words. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {D L : Type} [Fintype D] [DecidableEq D]

abbrev complexify {D : Type} [Fintype D] [DecidableEq D] :
    Mat D ℝ →+* Mat D ℂ := Complex.ofRealHom.mapMatrix

theorem slot_complex (k : ℕ) (i : Fin k) (A : Mat D ℝ) :
    complexify (atSlot i A) = atSlot i (complexify A) := by
  ext x y
  change Complex.ofReal (atSlot i A x y) = _
  rw [slot_apply,slot_apply]
  split
  · rfl
  exact Complex.ofReal_zero

theorem act_complex (k : ℕ) (A : Mat D ℝ) : complexify (act k A) = act k (complexify A) := by
  simp only [act,map_sum,slot_complex]

theorem acted_complex (k : ℕ) (A : L → Mat D ℝ) (w : List L) :
    complexify (acted k A w) = acted k (fun l => complexify (A l)) w := by
  induction w with
  | nil => exact map_one _
  | cons l w ih =>
    change complexify (act k (A l) * acted k A w) = _ * _
    rw [map_mul,act_complex,ih]; rfl

theorem symTr_complex (k : ℕ) (A : Mat (Multi k D) ℝ) :
    symTr k (complexify A) = Complex.ofReal (symTr k A) := by
  rw [symTr_apply, symTr_apply]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum]
  rfl

def RealNN (z : ℂ) : Prop := ∃ r : ℝ, 0 ≤ r ∧ z = r

theorem RealNN.re {z : ℂ} (h : RealNN z) : 0 ≤ z.re := by
  obtain ⟨r,hr,rfl⟩ := h; exact hr

theorem RealNN.im {z : ℂ} (h : RealNN z) : z.im = 0 := by
  obtain ⟨_,_,rfl⟩ := h; rfl

theorem RealNN.mul {z w : ℂ} (h : RealNN z) (g : RealNN w) : RealNN (z*w) := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := g
  exact ⟨r*s, mul_nonneg hr hs, (Complex.ofReal_mul _ _).symm⟩

theorem RealNN.add {z w : ℂ} (h : RealNN z) (g : RealNN w) : RealNN (z+w) := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := g
  exact ⟨r+s, add_nonneg hr hs, (Complex.ofReal_add _ _).symm⟩

theorem realNN_sum {s : Finset L} {f : L → ℂ} (h : ∀ l ∈ s, RealNN (f l)) : RealNN (∑ l ∈ s, f l) := by
  refine ⟨∑ l ∈ s, (f l).re,sum_nonneg fun l hl => (h l hl).re,?_⟩
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun l hl => Complex.ext rfl (h l hl).im

theorem realNN_prod {s : Finset L} {f : L → ℂ} (h : ∀ l ∈ s, RealNN (f l)) : RealNN (∏ l ∈ s, f l) := by
  refine ⟨∏ l ∈ s, (f l).re,prod_nonneg fun l hl => (h l hl).re,?_⟩
  rw [Complex.ofReal_prod]
  exact prod_congr rfl fun l hl => Complex.ext rfl (h l hl).im

theorem symGap_nn {T : L → Mat Color ℂ} {A : L → Mat Color ℝ} {U V : Mat Color ℂ}
    (h₁ : U*V = 1) (h₂ : V*U = 1) (he : ∀ l, U * T l = complexify (A l) * U)
    (ha : ∀ l, PositiveEntries (A l)) (m : ℕ) (w : List L) :
    RealNN (symGap m T w) := by
  have ht (k : ℕ) : symTr k (acted k T w) = Complex.ofReal (symTr k (acted k A w)) := by
    rw [symTr_change h₁ h₂ he, ← acted_complex, symTr_complex]
  cases m with
  | zero => exact ⟨_,symTr_nn ha w 1,ht 1⟩
  | succ k =>
    refine ⟨_, sub_nonneg.mpr ((symTr_next ha w k).trans (symTr_next ha w (k+1))), ?_⟩
    rw [symGap,ht,ht,Complex.ofReal_sub]

theorem local_cone {m : ℕ} {P : L → PairMat m} {T : L → Mat Color ℂ} {A : L → Mat Color ℝ}
    {U V : Mat Color ℂ} (h : ∀ l, Linked m (P l) (T l))
    (h₁ : U*V = 1) (h₂ : V*U = 1) (he : ∀ l, U * T l = complexify (A l) * U)
    (ha : ∀ l, PositiveEntries (A l)) (w : List L) : RealNN (w.map P).prod.trace := by
  rw [linked_trace h]
  exact symGap_nn h₁ h₂ he ha m w

end QXY
