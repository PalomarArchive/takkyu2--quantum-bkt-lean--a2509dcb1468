module

public import QXY.CompactTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a compact square trial to every sufficiently large torus. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}

structure Sketch (r h : ℕ) (L : ℝ) (f : Sheet) : Prop where
  radius : r ≤ h
  legal : Simple f
  positive : 0 ≤ L
  step : ∀ x y, sep x y ≤ 1 → |f x - f y| ≤ L
  plateau : ∀ x, lev x ≤ r → f x = 1
  far : ∀ x, h ≤ lev x → f x = 0

def mount (f : Sheet) (c : Site n) (h : ℕ) (x : Plane) :=
  if u : footprint {c} h (project n x) then f u.choose.2 else 0

theorem alone (hn : 2*h < side n) (c : Site n) : Spaced {c} h :=
  ⟨hn,by simp [Apart]⟩

theorem mount_loop (c : Site n) (f : Sheet) (h : ℕ) :
    Lifted n 0 (mount f c h) := by
  intro x u hu
  simp [mount,hu]

theorem mount_chart (hn : 2*h < side n) (hu : project n u = c) (hx : sep u x ≤ h) :
    mount f c h x = f (x-u) := by
  have ht : Located {c} h (project n x) c (x-u) :=
    ⟨mem_singleton_self _,by rwa [lev_sep,sep_symm],by rw [proj_offset,map_sub,hu,add_sub_cancel]⟩
  have hh : footprint {c} h (project n x) := ⟨(c,x-u),ht⟩
  rw [mount,dite_eq_left hh,((alone hn c).one hh.choose_spec ht).2]

theorem Sketch.zero (hf : Sketch r h L f) (hx : h ≤ dist c (project n x)) :
    mount f c h x = 0 := by
  unfold mount
  split
  next ht =>
    have h' : outside {c} h (project n x) := by simpa [outside]
    exact hf.far _ (h'.chart ht.choose_spec)
  rfl

theorem Sketch.short (hf : Sketch r h L f) (hn : 2*h < side n)
    (hx : dist c (project n x) < h) (hy : sep x y ≤ 1) :
    |mount f c h x - mount f c h y| ≤ L := by
  obtain ⟨u,hu,hv⟩ := dist_lift x c
  rw [sep_symm,dist_symm] at hv
  rw [mount_chart hn hu (hv.trans_le hx.le),
    mount_chart hn hu (show sep u y ≤ h by have := sep_tri u x y; omega)]
  exact hf.step _ _ (by simpa only [sub_eq_add_neg,sep_add] using hy)

theorem Sketch.lipschitz (hf : Sketch r h L f) (hn : 2*h < side n) (c : Site n) :
    Slope (mount f c h) L := by
  refine slope_of_local ?_
  intro x y hxy
  rcases lt_or_ge (dist c (project n x)) h with hx|hx
  · exact hf.short hn hx hxy
  rcases lt_or_ge (dist c (project n y)) h with hy|hy
  · rw [abs_sub_comm]
    exact hf.short hn hy (by rwa [sep_symm])
  simpa [hf.zero hx,hf.zero hy] using hf.positive

theorem Sketch.probe (hf : Sketch r h L f) (hn : 2*h < side n) (c : Site n) :
    Probe c r h (mount f c h) := by
  have hr (x) (hx : project n x = c) : mount f c h x = 1 := by
    rw [mount_chart hn hx (by simp [sep]),sub_self,hf.plateau _ (by simp [lev,sep])]
  refine ⟨⟨?_,⟨0,mount_loop c f h⟩,L,hf.positive,hf.lipschitz hn _⟩,
    mount_loop c f h,hr _ (project_pick c),?_,fun _ hh => hf.zero hh⟩
  · intro x
    unfold mount
    split
    · exact hf.legal _
    exact ration_zero
  intro u hu x hx
  rw [hr u hu,mount_chart hn hu (hx.trans hf.radius)]
  exact hf.plateau _ (by rwa [lev_sep,sep_symm])

theorem Sketch.energy (hf : Sketch r h L f) (hn : 2*h < side n) (c : Site n) :
    Ray.energy (curl n (mount f c h)) = series (edges h) f := by
  have hz (q : Bond n) (hq : q ∉ band {c} h) : curl n (mount f c h) q = 0 := by
    have hv := (dual_ends q).1
    have hl : outside {c} h (project n (left q)) := by
      by_contra he
      obtain ⟨u,hu,hs⟩ := covered he
      exact hq (band_member hu hs.le (by have := sep_tri u (left q) (right q); omega))
    have hr : outside {c} h (project n (right q)) := by
      by_contra he
      obtain ⟨u,hu,hs⟩ := covered he
      rw [sep_symm] at hv
      exact hq (band_member hu (by have := sep_tri u (right q) (left q); omega) hs.le)
    rw [curl_at,hf.zero (hl c (mem_singleton_self _)),hf.zero (hr c (mem_singleton_self _)),sub_zero]
  have hw (x) (hx : lev x ≤ h) : view (mount f c h) c x = f x := by
    rw [view,mount_chart hn (project_pick c) (by rwa [sep_offset]),add_sub_cancel_left]
  rw [Ray.energy,← sum_add_sum_compl (band {c} h),(alone hn c).cost (mount_loop _ _ _),
    sum_singleton,sum_eq_zero (s:=(band {c} h)ᶜ) (fun q hq => by rw [hz _ (mem_compl.mp hq)]; norm_num),
    add_zero]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨ha,hb⟩ := in_edges.mp he
  rw [hw _ hb,hw _ (ha.lower.trans hb)]

end QXY.Rings
