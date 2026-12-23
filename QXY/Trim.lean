module

public import QXY.Flatten
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Patching a separated family. The size of the new field depends only on nearby old values. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n j : ℕ} {v v₀ : Stream n} {s : Roads n j} {K : Mask n} {c : Site n}
  {A : Finset (Site n)} {e : Bond n}

def adjust (v : Stream n) (s : Roads n j) (A : Finset (Site n)) : Surface n :=
  ∑ c ∈ A, patch v s c

def trim (v : Stream n) (s : Roads n j) (A : Finset (Site n)) := v - rot n (adjust v s A)

theorem no_change (v : Stream n) (s : Roads n j) (h : ∀ c ∈ A, 17*radius j < dist c e.1) :
    trim v s A e = v e := by
  rw [trim,Pi.sub_apply,adjust,map_sum]
  simp only [Finset.sum_apply]
  rw [sum_eq_zero (fun c hc => patch_far v s (h c hc)),sub_zero]

theorem trim_at (v : Stream n) (s : Roads n j) (hs : Spread j A) (hc : c ∈ A)
    (he : dist c e.1 ≤ 17*radius j) : trim v s A e = v e - rot n (patch v s c) e := by
  rw [trim,Pi.sub_apply,adjust,map_sum]
  simp only [Finset.sum_apply]
  congr 1
  refine sum_eq_single_of_mem c hc (fun x hx hxc => patch_far v s ?_)
  have hd := hs x hx c hc hxc
  have ht := dist_tri x e.1 c
  rw [dist_symm e.1 c] at ht
  have := margin j
  omega

theorem trim_closed (hs : Respects K s) (hh : huge n j) (ha : Spread j A)
    (hv : ∀ c ∈ A, Solenoidal v c (24*radius j)) (hk : Closed K v) :
    Closed (deeper K j A) (trim v s A) := by
  intro e he
  rcases he with he | ⟨c,hc,ht⟩
  · rw [trim,Pi.sub_apply,adjust,map_sum]
    simp only [Finset.sum_apply]
    rw [hk e he,sum_eq_zero (fun c hc => patch_preserves hs hh (hv c hc) hk e he),sub_zero]
  have h := dist_tri c (tail e) e.1
  rw [dist_symm (tail e) e.1] at h
  have hz : dist c e.1 ≤ 17*radius j := by
    have := (ends e).1
    have := ht.1
    have := radius_pos j
    omega
  rw [trim_at v s ha hc hz,patch_near s hh (hv c hc) hz,rot_at,plateau_one s c ht.1,
    plateau_one s c ht.2]
  ring

def Controlled (j : ℕ) (v₀ v : Stream n) :=
  ∀ e : Bond n, ∃ b : Bond n, dist e.1 b.1 ≤ radius j ∧ |v e| ≤ (64:ℝ)^j * |v₀ b|

theorem controlled_start (v : Stream n) : Controlled 0 v v :=
  fun e => ⟨e,by simp,by simp⟩

theorem local_control (h : Controlled j v₀ v) (s : Roads n j) (hh : huge n j) (ha : Spread j A)
    (hc : c ∈ A) (hv : Solenoidal v c (24*radius j)) (he : dist c e.1 ≤ 17*radius j) :
    ∃ b : Bond n, dist c b.1 ≤ 25*radius j ∧ |trim v s A e| ≤ (64:ℝ)^(j+1)*|v₀ b| := by
  let D := univ.filter fun b : Bond n => dist c b.1 ≤ 24*radius j
  have hd : D.Nonempty := ⟨(c,false),by simp [D]⟩
  obtain ⟨a,ha₀,ha₁⟩ := exists_max_image D (fun x => |v x|) hd
  obtain ⟨b,hb,ht⟩ := h a
  have hd' := (mem_filter.mp ha₀).2
  refine ⟨b,(dist_tri _ a.1 _).trans (by omega),?_⟩
  rw [trim_at v s ha hc he,pow_succ',mul_assoc]
  exact (patch_le s hh hv he (fun x hx => ha₁ x (mem_filter.mpr ⟨mem_univ _,hx⟩))
    (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem controlled_next (h : Controlled j v₀ v) (s : Roads n j) (hh : huge n j)
    (ha : Spread j A) (hv : ∀ c ∈ A, Solenoidal v c (24*radius j)) :
    Controlled (j+1) v₀ (trim v s A) := by
  intro e
  by_cases he : ∀ c ∈ A, 17*radius j < dist c e.1
  · rw [no_change v s he]
    obtain ⟨b,hb,ht⟩ := h e
    exact ⟨b,by rw [radius_succ]; omega,ht.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (abs_nonneg _))⟩
  push Not at he
  obtain ⟨c,hc,he⟩ := he
  obtain ⟨b,hb,ht⟩ := local_control h s hh ha hc (hv c hc) he
  rw [dist_symm] at he
  exact ⟨b,(dist_tri _ c _).trans (by rw [radius_succ]; omega),ht⟩

end QXY.Dipole
