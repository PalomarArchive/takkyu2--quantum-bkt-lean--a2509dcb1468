module

public import QXY.CoverBonds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two gradients meeting at an output bond come from a common small set at the input. -/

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
variable {D k : ℕ} {X : Set Plane}

def Tight (X : Set Plane) (D : ℕ) : Prop := ∀ x ∈ X, ∀ y ∈ X, sep x y ≤ D
def ConstantOn (f : Sheet) (X : Set Plane) : Prop := ∀ x ∈ X, ∀ y ∈ X, f x = f y

def nearCenter (A : Finset (Site n)) (X : Set Plane) (h : ℕ) (u : Plane) :=
  project n u ∈ A ∧ ∃ x ∈ X, sep x u < h

def expand (A : Finset (Site n)) (X : Set Plane) (h : ℕ) : Set Plane :=
  {x | x ∈ X ∨ ∃ u, nearCenter A X h u ∧ sep u x ≤ h}

theorem oneCenter (hd : 2*h+D ≤ k+2) (hl : k < side n) (ha : Apart k A)
    (hx : Tight X D) (hu : nearCenter A X h u) (hv : nearCenter A X h v) : u = v := by
  obtain ⟨hu,x,h₁,h₂⟩ := hu
  obtain ⟨hv,y,h₃,h₄⟩ := hv
  have hm : sep u v ≤ k := by
    rw [sep_symm] at h₂
    have := sep_tri u x v
    have := sep_tri x y v
    have := hx _ h₁ _ h₃
    omega
  by_contra hn
  by_cases he : project n u = project n v
  · exact hl.not_ge ((wrap_size he hn).trans hm)
  exact (ha _ hu _ hv he).not_ge ((dist_le rfl rfl).trans hm)

theorem expand_bound (hd : 2*h+D ≤ k+2) (hl : k < side n) (ha : Apart k A)
    (hx : Tight X D) (hp : 0 < h) (hm : 0 < D) : Tight (expand A X h) (D+2*h-1) := by
  have h₁ {x y u} (hy : y ∈ X) (hu : nearCenter A X h u) (hs : sep u x ≤ h) :
      sep y x ≤ D+2*h-1 := by
    obtain ⟨_,z,hz,he⟩ := hu
    have := hx _ hy _ hz
    have := sep_tri y z u
    have := sep_tri y u x
    omega
  rintro x (hx'|⟨u,hu,hs⟩) y (hy'|⟨v,hv,ht⟩)
  · have := hx _ hx' _ hy'; omega
  · exact h₁ hx' hv ht
  · rw [sep_symm]
    exact h₁ hy' hu hs
  have he := oneCenter hd hl ha hx hu hv
  subst v
  rw [sep_symm] at hs
  have := sep_tri x u y
  omega

theorem Placed.constant (hp : Placed A r h w L f g G) (hf : Lifted n p f)
    (hc : ConstantOn f (expand A X h)) : ConstantOn g X := by
  have he (x) (hx : x ∈ X) : g x = f x := by
    by_cases ht : outside A h (project n x)
    · exact hp.fixed _ ht
    obtain ⟨u,hu,hs⟩ := covered ht
    have hm (v : Plane) (hv : lev v ≤ h) :
        view f (project n u) v = f x - (f u-f (pick (project n u))) := by
      have ha := origin_shift hf u v
      have hb : u+v ∈ expand A X h := .inr ⟨u,⟨hu,x,hx,by rwa [sep_symm]⟩,by rwa [sep_offset]⟩
      rw [hc _ hb _ (.inl hx)] at ha
      linarith only [ha]
    rw [hp.atPoint hf hu hs.le,(hp.repair _ hu).preserve _ hm _ (by rw [lev_sep,sep_symm]; exact hs.le)]
    ring
  exact fun x hx y hy => (he _ hx).trans ((hc _ (.inl hx) _ (.inl hy)).trans (he _ hy).symm)

end QXY.Rings
