module

public import QXY.TileCover
public import QXY.GlobalSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Paste all disjoint corrections by changing a periodic part of the height. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}

abbrev Charts (n : ℕ) := Site n → Plane → ℝ

def view (f : Plane → ℝ) (c : Site n) (x : Plane) := f (pick c+x)

def edit (f : Plane → ℝ) (G : Charts n) (A : Finset (Site n)) (h : ℕ) (s : Site n) :=
  if u : footprint A h s then G u.choose.1 u.choose.2-view f u.choose.1 u.choose.2
  else 0

def paste (f : Plane → ℝ) (G : Charts n) (A : Finset (Site n)) (h : ℕ) (x : Plane) :=
  f x + edit f G A h (project n x)

structure Placed (A : Finset (Site n)) (r h : ℕ) (w L : ℝ) (f g : Plane → ℝ)
    (G : Charts n) : Prop where
  repair : ∀ c ∈ A, Repair r h w L (view f c) (G c)
  frame : ∀ c ∈ A, ∀ x, lev x ≤ h → g (pick c+x) = G c x
  fixed : ∀ x, outside A h (project n x) → g x = f x
  equiv : ∀ x u, project n u = 0 → g (x+u)-g x = f (x+u)-f x

variable {G : Charts n}

def applyAll (A : Finset (Site n)) (h : ℕ) (U : Device) (f : Sheet) :=
  paste f (fun c => U (view f c)) A h

theorem applyAll_straight {U : Device} (hu : Straight U) :
    Straight (applyAll A h U) := by
  intro g f a
  have hm (c : Site n) : view (g-a • f) c = view g c-a • view f c := rfl
  ext x
  simp only [applyAll,paste,edit,hm,show ∀ f g, U (g-a • f) = U g-a • U f from fun f g => hu g f a,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul]
  split <;> ring

theorem Cap.install (hc : Cap r h w) (hs : Spaced A h) :
    ∃ U, Straight U ∧ ∀ {f : Sheet} {L : ℝ}, Simple f → Slope f L → 0 ≤ L →
      ∃ G, Simple (U f) ∧ Placed A r h w L f (U f) G := by
  obtain ⟨U,hu,ht⟩ := hc.repair
  refine ⟨applyAll A h U, applyAll_straight hu,?_⟩
  intro f L hf hh hl
  let G := fun c : Site n => U (view f c)
  have hG (c : Site n) : Repair r h w L (view f c) (G c) :=
    ht (fun _ => hf _) (hh.translated _) hl
  change ∃ V, Simple (paste f G A h) ∧ Placed _ _ _ _ _ f (paste f G A h) V
  refine ⟨G,?_,fun c _ => hG c,?_,?_,?_⟩
  · intro x
    apply (hf x).add
    rw [edit]
    split
    next hu => exact ((hG _).grid _).sub (hf _)
    exact ration_zero
  · intro c ha x hx
    have he : Located A h (project n (pick c+x)) c x := ⟨ha,hx,rfl⟩
    have hp : footprint A h (project n (pick c+x)) := ⟨(c,x),he⟩
    obtain ⟨h₁,h₂⟩ := hs.one hp.choose_spec he
    rw [paste,edit,dite_eq_left hp,h₁,h₂,view,add_sub_cancel]
  · intro x hx
    rw [paste,edit]
    split
    next hp =>
      have ht := hx.chart hp.choose_spec
      rw [(hG _).rim _ ht,sub_self,add_zero]
    rw [add_zero]
  intro x u hu
  rw [paste,paste,map_add,hu,add_zero,add_sub_add_right_eq_sub]

theorem Placed.lift (hp : Placed A r h w L f g G) (hf : Lifted n p f) : Lifted n p g := by
  intro x u hu
  rw [← sub_eq_iff_eq_add',hp.equiv _ _ hu,hf x u hu]
  ring

theorem Placed.change (hp : Placed A r h w L f g G)
    (hc : project n u ∈ A) (hx : lev x ≤ h) :
    g (u+x) = G (project n u) x + (f (u+x)-view f (project n u) x) := by
  have hz : project n (u-pick (project n u)) = 0 := by rw [map_sub,project_pick,sub_self]
  have he := hp.equiv (pick (project n u)+x) _ hz
  rw [show pick (project n u)+x + (u-pick (project n u)) = u+x by rw [add_comm,← add_assoc,sub_add_cancel],hp.frame _ hc _ hx] at he
  rw [view]
  linarith

theorem origin_shift (hf : Lifted n p f) (u x : Plane) :
    f (u+x)-view f (project n u) x = f u-f (pick (project n u)) := by
  have hz : project n (u-pick (project n u)) = 0 := by rw [map_sub,project_pick,sub_self]
  have he := hf (pick (project n u)+x) _ hz
  have ht := hf (pick (project n u)) _ hz
  rw [show pick (project n u)+x + (u-pick (project n u)) = u+x by
    rw [add_comm,← add_assoc,sub_add_cancel]] at he
  rw [add_sub_cancel] at ht
  rw [view,he,ht]
  ring

theorem Placed.atPoint (hp : Placed A r h w L f g G) (hf : Lifted n p f)
    (hc : project n u ∈ A) (hx : sep u x ≤ h) :
    g x = G (project n u) (x-u) + (f u-f (pick (project n u))) := by
  have hx' : lev (x-u) ≤ h := by rwa [lev_sep,sep_symm]
  have he := hp.change hc hx'
  rw [origin_shift hf,add_sub_cancel] at he
  exact he

theorem covered {x : Plane} (hh : ¬outside A h (project n x)) :
    ∃ u, project n u ∈ A ∧ sep u x < h := by
  unfold outside at hh
  push Not at hh
  obtain ⟨c,hc,he⟩ := hh
  obtain ⟨u,hu,hv⟩ := dist_lift x c
  rw [sep_symm,dist_symm] at hv
  exact ⟨u,hu.symm ▸ hc,hv.trans_lt he⟩

end QXY.Rings
