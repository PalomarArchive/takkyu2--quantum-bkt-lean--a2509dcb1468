module

public import QXY.Gather
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the plateaux constant after any averaging supported in a specified square. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n a d : ℕ} {i j : Scale} {s : Metric n i} {A : Finset (Site n)}
    {f g : Plane → ℝ}

def Quiet (a : ℕ) (s : Metric n i) (f : Plane → ℝ) :=
  ∀ x y, (∀ v, sep v 0 ≤ a →
    s.trip (x+v) (y+v) 0 ∧ s.trip (y+v) (x+v) 0) → f x = f y

theorem Quiet.admitsAll (hf : Quiet a s f) : Admits (Quiet a s) f :=
  ⟨hf,fun _ hg _ x y h => by
    simp only [Pi.sub_apply,Pi.smul_apply,hg x y h,hf x y h]⟩

theorem Level.quiet (hf : Level s f) : Quiet a s f := by
  intro x y ht
  obtain ⟨h,k⟩ := ht 0 (by rw [sep_self]; omega)
  rw [add_zero,add_zero] at h k
  exact hf _ _ h k

variable (w : Jump i j) {hh : w.d < side n} {ha : Apart w.d A}

theorem Quiet.old (hf : Quiet a (shorten w s hh ha) f) : Quiet a s f := by
  intro x y h
  exact hf _ _ (fun v hv => ⟨Route.bare (h v hv).1,Route.bare (h v hv).2⟩)

theorem Quiet.center (hf : Quiet a (shorten w s hh ha) f) (hd : a ≤ i.r)
    {c : Site n} (hc : c ∈ A) : StillAt f c (i.r-a) := by
  intro x hx y hy
  have he : over A x := by rw [over,hx]; exact hc
  apply hf
  intro v hv
  have hu (u : Plane) (hu : sep x u ≤ i.r-a) : Club i x (u+v) := by
    have hv' := sep_add v 0 u
    rw [add_comm v,zero_add,sep_symm] at hv'
    have := sep_tri x u (u+v)
    unfold Club
    omega
  have hy' := hu _ hy
  have hx' := hu x (by rw [sep_self]; omega)
  exact ⟨Route.jump he hy' hx',Route.jump he hx' hy'⟩

theorem quiet_first (n a : ℕ) (i : Scale) (hi : i.D = 1) (hb : i.B = 0) :
    ∃ s : Metric n i, ∀ f, Quiet a s f := by
  let s : Metric n i := {
    trip := (ordinary n).trip
    direct := (ordinary n).direct
    chain := (ordinary n).chain
    move := (ordinary n).move
    bound := fun h => by rw [hi,hb]; exact (ordinary n).bound h }
  refine ⟨s,fun f => Level.quiet (s := s) ?_⟩
  intro x y h _
  change sep x y ≤ 0 at h
  rw [sep_zero (Nat.eq_zero_of_le_zero h)]

end QXY.Rough
