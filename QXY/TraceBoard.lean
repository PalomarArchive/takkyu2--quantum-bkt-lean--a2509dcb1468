module

public import QXY.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A trace inequality by reflection at a maximizing word

The finite alphabet is closed under transpose. A maximum over words of length
2n is also attained on a word made of n copies of a single A Aᵀ.
-/

@[expose] public section
noncomputable section

open Classical Finset Matrix

namespace QXY.Board

variable {I : Type} [Fintype I] [DecidableEq I]

def words (s : Finset (Matrix I I ℝ)) : ℕ → Finset (Matrix I I ℝ)
  | 0 => {1}
  | k+1 => (s ×ˢ words s k).image fun p => p.1 * p.2

variable {s : Finset (Matrix I I ℝ)} {a b w : Matrix I I ℝ} {k l n : ℕ}

theorem zero : (1 : Matrix I I ℝ) ∈ words s 0 := by rw [words]; exact mem_singleton_self _

theorem succ : w ∈ words s (k+1) ↔ ∃ x ∈ s, ∃ y ∈ words s k, x * y = w := by
  rw [words, mem_image]
  constructor
  · rintro ⟨⟨x,y⟩, h, he⟩
    exact ⟨x, (mem_product.mp h).1, y, (mem_product.mp h).2, he⟩
  · rintro ⟨x,h,y,g,e⟩
    exact ⟨(x,y), mem_product.mpr ⟨h,g⟩, e⟩

theorem letter (ha : a ∈ s) : a ∈ words s 1 := succ.mpr ⟨a,ha,1,zero,mul_one _⟩

theorem combine (ha : a ∈ words s k) (hb : b ∈ words s l) :
    a * b ∈ words s (k+l) := by
  induction k generalizing a with
  | zero =>
    rw [words, mem_singleton] at ha
    simpa only [ha, one_mul, zero_add] using hb
  | succ k ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := succ.mp ha
    rw [Nat.succ_add, mul_assoc]
    exact succ.mpr ⟨x,hx,_,ih hy,rfl⟩

theorem divide (h : w ∈ words s (k+l)) :
    ∃ x ∈ words s k, ∃ y ∈ words s l, x * y = w := by
  induction k generalizing w with
  | zero =>
    rw [zero_add] at h
    exact ⟨1,zero,w,h,one_mul _⟩
  | succ k ih =>
    rw [Nat.succ_add] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := succ.mp h
    obtain ⟨u,hu,v,hv,rfl⟩ := ih hy
    exact ⟨x*u,succ.mpr ⟨x,hx,u,hu,rfl⟩,v,hv,mul_assoc ..⟩

theorem power (ha : a ∈ s) (k : ℕ) : a^k ∈ words s k := by
  induction k with
  | zero => rw [pow_zero]; exact zero
  | succ k ih => exact succ.mpr ⟨a,ha,_,ih,(pow_succ' _ _).symm⟩

def Stable (s : Finset (Matrix I I ℝ)) : Prop := ∀ x ∈ s, xᵀ ∈ s

theorem reflect (hs : Stable s) (h : w ∈ words s k) : wᵀ ∈ words s k := by
  induction k generalizing w with
  | zero => rw [words, mem_singleton] at h; rw [h, transpose_one]; exact zero
  | succ k ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := succ.mp h
    rw [transpose_mul]
    exact combine (ih hy) (letter (hs x hx))

omit [DecidableEq I] in
theorem schwarz (x y : Matrix I I ℝ) : 2 * (x*y).trace ≤ (x*xᵀ).trace + (yᵀ*y).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (x i j - y j i)]

def alt (a : Matrix I I ℝ) : ℕ → Matrix I I ℝ
  | 0 => 1
  | k+1 => a * alt aᵀ k

theorem alt_mem (hs : Stable s) (ha : a ∈ s) (k : ℕ) : alt a k ∈ words s k := by
  induction k generalizing a with
  | zero => exact zero
  | succ k ih => exact succ.mpr ⟨a,ha,_,ih (hs _ ha),rfl⟩

theorem alt_square (a : Matrix I I ℝ) (k : ℕ) : alt a k * (alt a k)ᵀ = (a * aᵀ)^k := by
  induction k generalizing a with
  | zero => simp [alt]
  | succ k ih =>
    have hs : SemiconjBy a (aᵀ * a) (a * aᵀ) := (mul_assoc ..).symm
    rw [alt, transpose_mul, ← mul_assoc, mul_assoc a (alt aᵀ k), ih, transpose_transpose,
      (hs.pow_right k).eq, mul_assoc, pow_succ]

theorem alt_next (hs : Stable s) (ha : a ∈ s) (k : ℕ) :
    ∃ z ∈ s, alt a (k+1) = alt a k * z ∧ alt a (k+2) = alt a (k+1) * zᵀ := by
  induction k generalizing a with
  | zero => exact ⟨a,ha,by simp [alt],by simp [alt]⟩
  | succ k ih =>
    obtain ⟨z,hz,h,h'⟩ := ih (hs _ ha)
    exact ⟨z,hz, by rw [alt, h, ← mul_assoc]; rfl,
      by rw [alt, h', ← mul_assoc]; rfl⟩

def Top (s : Finset (Matrix I I ℝ)) (n : ℕ) (r : ℝ) : Prop :=
  ∀ x ∈ words s (n+n), x.trace ≤ r

variable {r : ℝ}

theorem mirror (hs : Stable s) (ht : Top s n r) (ha : a ∈ words s n) (hb : b ∈ words s n)
    (h : (a*b).trace = r) : (a*aᵀ).trace = r := by
  have h₁ := ht _ (combine ha (reflect hs ha))
  have h₂ := ht _ (combine (reflect hs hb) hb)
  linarith [schwarz a b]

def Prefix (s : Finset (Matrix I I ℝ)) (n : ℕ) (r : ℝ) (a : Matrix I I ℝ) (k : ℕ) : Prop :=
  ∃ w ∈ words s (n+n-k), (alt a k * w).trace = r

theorem grow (hs : Stable s) (ht : Top s n r) (ha : a ∈ s)
    (hk : k+1 < n) (hp : Prefix s n r a (k+1)) : Prefix s n r a (k+2) := by
  obtain ⟨w,hw,e⟩ := hp
  rw [show n+n-(k+1) = n+(n-(k+1)) by omega] at hw
  obtain ⟨v,hv,u,hu,rfl⟩ := divide hw
  have h₀ := combine hu (alt_mem hs ha (k+1))
  rw [Nat.sub_add_cancel hk.le] at h₀
  rw [← mul_assoc, trace_mul_cycle] at e
  have h := mirror hs ht h₀ hv e
  obtain ⟨z,hz,hz₁,hz₂⟩ := alt_next hs ha k
  rw [transpose_mul, hz₁, transpose_mul] at h
  have he : (alt a (k+2) * ((alt a k)ᵀ * (uᵀ * u))).trace = r := by
    rw [hz₂, hz₁]
    rw [mul_assoc u, trace_mul_comm u] at h
    simp only [mul_assoc] at h ⊢
    exact h
  have ht' := combine (reflect hs (alt_mem hs ha k)) (combine (reflect hs hu) hu)
  rw [show k+(n-(k+1)+(n-(k+1))) = n+n-(k+2) by omega] at ht'
  exact ⟨_,ht',he⟩

theorem maximum (hs : Stable s) (hn : 0 < n) (hw : w ∈ words s (n+n)) :
    ∃ a ∈ s, w.trace ≤ ((a * aᵀ)^n).trace := by
  obtain ⟨v,hv,ht⟩ := exists_max_image _ Matrix.trace ⟨w,hw⟩
  have h : Top s n v.trace := ht
  rw [show n+n = (n+n-1)+1 by omega] at hv
  obtain ⟨a,ha,b,hb,he⟩ := succ.mp hv
  have h₁ : Prefix s n v.trace a 1 :=
    ⟨b,hb,by simp only [alt, mul_one, he]⟩
  have h₂ (k : ℕ) (hk : k < n) : Prefix s n v.trace a (k+1) := by
    induction k with
    | zero => exact h₁
    | succ k ih => exact grow hs h ha hk (ih (by omega))
  obtain ⟨u,hu,eu⟩ : Prefix s n v.trace a n := by
    simpa only [Nat.sub_add_cancel hn] using h₂ (n-1) (by omega)
  rw [show n+n-n = n by omega] at hu
  have heq := mirror hs h (alt_mem hs ha n) hu eu
  rw [alt_square] at heq
  exact ⟨a,ha,(ht _ hw).trans_eq heq.symm⟩

end QXY.Board
