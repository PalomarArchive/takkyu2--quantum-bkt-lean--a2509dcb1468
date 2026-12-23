module

public import QXY.PhaseGame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite denominators may grow along the decision tree. Only the initial constraints must handle all grids. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j d r b : ℕ} {c : Site n} {f g : Plane → ℝ} {M : Medium n}
  {R S T : Rules} {p q : ℝ}

def Wins (M : Medium n) (R : Rules) (p : ℝ) := ∃ d, 0 < d ∧ Game M d R p

theorem Wins.weaken (h : Wins M R p) (hs : ∀ f, Direction n f → R f → S f) :
    Wins M S p := by
  obtain ⟨d,hd,hg⟩ := h
  exact ⟨d,hd,fun a ha hp =>
    hg a ha (fun f hf he hr => hp f hf he (hs f hf hr))⟩

theorem Game.multiple (h : Game M d R p) (hr : 0 < r) : Game M (d*r) R p :=
  fun a ha hp => h a ha fun f hf hg hs => hp f hf (hg.refine hr) hs

theorem Wins.branch (hf : Pulse c r b f) (ht : R f)
    (hs : ∀ g, S g → R (g - (g (pick c)) • f))
    (hu : ∀ g, T g → R g ∧ StillAt g c (b+1))
    (h₁ : Wins M S p) (h₂ : Wins M T q) : Wins M R (mix p q) := by
  obtain ⟨d,hd,h₁⟩ := h₁
  obtain ⟨e,he,h₂⟩ := h₂
  have hi := Nat.mul_pos hd he
  let _ : NeZero (d*e) := ⟨hi.ne'⟩
  have hm := h₂.multiple hd
  rw [Nat.mul_comm e] at hm
  refine ⟨d*e*r,Nat.mul_pos hi hf.pos,game_branch hf ht ?_ hu (h₁.multiple he) hm⟩
  intro g _ hg h
  obtain ⟨k,hk⟩ := hg (pick c)
  exact ⟨k,by rw [← hk]; exact hs _ h⟩

def Whole (f : Plane → ℝ) (x : Plane) : Prop := ∃ k : ℤ, f x = k

def Pin (f : Plane → ℝ) (c : Site n) (d : ℕ) :=
  StillAt f c d ∧ Whole f (pick c)

theorem Pin.shrink (h : Pin f c d) (hr : r ≤ d) : Pin f c r :=
  ⟨fun x hx y hy => h.1 x hx y (hy.trans hr), h.2⟩

theorem whole_lift (hf : Direction n f) (hc : Whole f (pick c)) {x : Plane}
    (hx : project n x = c) : Whole f x := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨k,hk⟩ := hc
  have e : project n (x-pick c) = 0 := by rw [map_sub,hx,project_pick,sub_self]
  have hv : ((↑(x.2-(pick c).2) : Coord n)) = 0 := congrArg Prod.snd e
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hv
  have hs : (0:ℝ) < side n := by unfold side; positivity
  refine ⟨k+p*v,?_⟩
  rw [lifted_equal hp (hx.trans (project_pick _).symm),hk,← Int.cast_sub,hv]
  push_cast
  field_simp

theorem Pin.covers (h : Pin f c d) (hf : Direction n f) {y : Site n}
    (hr : dist c y + r ≤ d) : Pin f y r := by
  have ha : ∀ x, project n x = y → ∃ v, project n v = c ∧ sep v x = dist c y := by
    intro x hx
    obtain ⟨v,hv,he⟩ := dist_lift x c
    rw [hx,dist_symm,sep_symm] at he
    exact ⟨v,hv,he⟩
  constructor
  · intro x hx z hz
    obtain ⟨v,hv,he⟩ := ha x hx
    have := sep_tri v x z
    exact (h.1 v hv z (by omega)).trans (h.1 v hv x (by omega)).symm
  obtain ⟨v,hv,he⟩ := ha _ (project_pick y)
  obtain ⟨k,hk⟩ := whole_lift hf h.2 hv
  exact ⟨k,(h.1 v hv _ (by omega : sep v (pick y) ≤ d)).trans hk⟩

theorem still_sub {d : ℕ} (h : StillAt g c d) (k : StillAt f c d) (u : ℝ) :
    StillAt (g-u • f) c d := by
  intro x hx y hy
  simp only [Pi.sub_apply,Pi.smul_apply,h x hx y hy,k x hx y hy]

theorem flat_sub {s : Roads n j} (h : Flat s g) (k : Flat s f) (u : ℝ) :
    Flat s (g-u • f) := by
  intro x y h₁ h₂
  simp only [Pi.sub_apply,Pi.smul_apply,h _ _ h₁ h₂,k _ _ h₁ h₂]

theorem Pin.sub_zero (h : Pin g c d) (k : StillAt f c d) (he : f (pick c) = 0)
    (u : ℝ) : Pin (g-u • f) c d := by
  obtain ⟨a,ha⟩ := h.2
  exact ⟨still_sub h.1 k _,a,by simp [ha,he]⟩

def Admits (R : Rules) (f : Plane → ℝ) := R f ∧ ∀ g, R g → ∀ u : ℝ, R (g-u • f)

theorem Admits.and (h : Admits R f) (k : Admits S f) : Admits (fun g => R g ∧ S g) f :=
  ⟨⟨h.1,k.1⟩,fun g hg u => ⟨h.2 g hg.1 u,k.2 g hg.2 u⟩⟩

theorem flat_admits {s : Roads n j} (h : Flat s f) : Admits (Flat s) f :=
  ⟨h,fun _ hg u => flat_sub hg h u⟩

theorem pin_admits (h : StillAt f c d) (k : f (pick c) = 0) :
    Admits (fun g => Pin g c d) f := ⟨⟨h,0,by simp [k]⟩,fun _ hg => hg.sub_zero h k⟩

theorem pin_release (hf : Pulse c r b f) (hq : Admits R f) (hd : d ≤ b+1)
    (h : StillAt f c d) (he : f (pick c) = 1)
    (hs : Wins M (fun g => R g ∧ StillAt g c d) p)
    (ht : Wins M (fun g => R g ∧ Pin g c (b+1)) q) :
    Wins M (fun g => R g ∧ Pin g c d) (mix p q) := by
  refine Wins.branch hf ⟨hq.1,h,1,by simp [he]⟩ ?_ ?_ hs ht
  · intro g hg
    exact ⟨hq.2 _ hg.1 _,still_sub hg.2 h _,0,by simp [he]⟩
  intro g hg
  exact ⟨⟨hg.1,hg.2.shrink hd⟩,hg.2.1⟩

theorem zero_still (hf : Pulse c r b f) {x : Site n} (hd : b+d ≤ dist c x) :
    StillAt f x d ∧ f (pick x) = 0 := by
  have h : ∀ v, project n v = x → ∀ y, sep v y ≤ d → f y = 0 := by
    intro v hv y hy
    refine hf.far y ?_
    have hh := dist_tri c (project n y) x
    have he := dist_le (show project n y = _ from rfl) hv
    rw [sep_symm] at he
    omega
  exact ⟨fun v hv y hy => (h v hv y hy).trans (h v hv v (by rw [sep_self]; omega)).symm,
    h _ (project_pick x) _ (by rw [sep_self]; omega)⟩

end QXY.Ray
