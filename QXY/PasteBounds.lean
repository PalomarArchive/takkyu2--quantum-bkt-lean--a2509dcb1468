module

public import QXY.PasteCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pinning, finite range, and slope bounds of the periodic correction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}

variable {G : Charts n}

theorem Placed.pinned (hp : Placed A r h w L f g G) (hf : Lifted n p f)
    (hr : r ≤ h) (hc : c ∈ A) : StillAt g c r := by
  rintro u rfl x hx
  have hu : sep u u ≤ h := by simp [sep]
  rw [hp.atPoint hf hc (hx.trans hr),hp.atPoint hf hc hu,sub_self]
  congr 1
  exact (hp.repair _ hc).level _ (by rwa [lev_sep,sep_symm])

theorem Placed.localBound (hp : Placed A r h w L f g G) (hf : Lifted n p f)
    (hx : ¬outside A h (project n x)) (hy : sep x y ≤ 1) :
    |g x - g y| ≤ (1+2*w)*L := by
  obtain ⟨u,hu,hx⟩ := covered hx
  have hs : sep u y ≤ h := by have := sep_tri u x y; omega
  rw [hp.atPoint hf hu hx.le,hp.atPoint hf hu hs,add_sub_add_right_eq_sub]
  exact (hp.repair _ hu).slope _ _ (by simpa only [sub_eq_add_neg,sep_add] using hy)

theorem Placed.slope (hp : Placed A r h w L f g G) (hf : Lifted n p f)
    (hs : Slope f L) (hl : 0 ≤ L) (hw : 1 ≤ w) : Slope g ((1+2*w)*L) := by
  apply slope_of_local
  intro x y hxy
  by_cases hx : outside A h (project n x)
  · by_cases hy : outside A h (project n y)
    · rw [hp.fixed _ hx,hp.fixed _ hy]
      exact (hs x y).trans (mul_le_mul_of_nonneg_right (by
        have : (sep x y : ℝ) ≤ 1 := by exact_mod_cast hxy
        linarith) hl)
    rw [abs_sub_comm]
    exact hp.localBound hf hy (by rwa [sep_symm])
  exact hp.localBound hf hx hxy

theorem sep_offset (x v : Plane) : sep x (x+v) = lev v := by simp [lev,sep]

theorem Placed.flat (hp : Placed A r h w L f g G) (hf : Lifted n p f)
    (hx : Still f x (2*h)) : g x = f x := by
  by_cases ht : outside A h (project n x)
  · exact hp.fixed _ ht
  obtain ⟨u,hu,hs⟩ := covered ht
  have hm (v : Plane) (hv : lev v ≤ h) :
      view f (project n u) v = f x - (f u-f (pick (project n u))) := by
    have ha := origin_shift hf u v
    have hb : sep x (u+v) ≤ 2*h := by
      have hc := sep_tri x u (u+v)
      rw [sep_offset,sep_symm x u] at hc
      omega
    rw [hx _ hb] at ha
    linarith only [ha]
  rw [hp.atPoint hf hu hs.le,(hp.repair _ hu).preserve _ hm _ (by rw [lev_sep,sep_symm]; exact hs.le)]
  ring

end QXY.Rings
