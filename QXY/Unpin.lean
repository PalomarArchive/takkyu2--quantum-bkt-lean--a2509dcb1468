module

public import QXY.Patch
public import QXY.Begin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Propagation of period constraints with step-specific replacement costs. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rough

open QXY.Ray

variable {n d r b : ℕ} {c : Site n} {f : Plane → ℝ} {E : ℝ} {z : Chance}

def Play (M : Ground n) (d : ℕ) (R : Rules) (p : ℝ) :=
  ∀ a, Density M.w a → Allows n d R a → p * count M.w M.W a 0 ≤ score M.w M.W a

variable {M : Ground n} {R S T : Rules} {p q : ℝ}

theorem Play.stronger (h : Play M d R p) (hs : ∀ f, R f → S f) :
    Play M d S p := fun a ha h₁ => h a ha (fun f hf hg hr => h₁ f hf hg (hs f hr))

theorem play_zero (M : Ground n) (d : ℕ) (R : Rules) : Play M d R 0 := by
  intro a ha _
  rw [zero_mul]
  exact score_nn M.pos ha M.W

theorem play_branch [NeZero d] (hpay : Pays M E z) (hf : Patch c r b E f) (ht : R f)
    (hs : ∀ g, Direction n g → Grid d g → S g → ∃ k : ℤ, R (g-((k:ℝ)/d) • f))
    (hu : ∀ g, T g → R g ∧ StillAt g c b)
    (h₁ : Play M d S p) (h₂ : Play M d T q) :
    Play M (d*r) R (blend z p q) := by
  intro a ha h
  have hr := hf.grid.refine (NeZero.pos d)
  rw [Nat.mul_comm r] at hr
  have hper := h f ⟨0,hf.periodic⟩ hr ht
  have h₀ : flux n (curl n f) = 0 := by rw [flux_curl hf.periodic,Int.cast_zero]
  obtain ⟨v,u,hv,hu',hpass,hfail,hsum,hfree,hex⟩ :=
    hpay _ h₀ hf.cost hf.slope d a ha hper
  have hp : Allows n d S v := by
    intro g hg he hsg
    obtain ⟨k,hk⟩ := hs g hg he hsg
    have h₃ := h _ (hg.sub_zero hf.periodic _) (he.residual hf.grid hf.pos k) hk
    rw [map_sub,map_smul] at h₃
    exact hfree _ k h₃
  have hq : Allows n d T u := by
    intro g hg he htg
    obtain ⟨hsg,hg'⟩ := hu g htg
    exact hex _ (h _ hg (he.refine hf.pos) hsg) (hf.disjoint hg')
  have h₃ := h₁ _ hv hp
  have h₄ := h₂ _ hu' hq
  rw [hpass] at h₃
  rw [hfail] at h₄
  rw [← hsum,blend]
  exact le_trans (le_of_eq (by ring)) (add_le_add h₃ h₄)

def Can (M : Ground n) (R : Rules) (p : ℝ) := ∃ d, 0 < d ∧ Play M d R p

theorem Can.weaken (h : Can M R p) (hs : ∀ f, Direction n f → R f → S f) :
    Can M S p := by
  obtain ⟨d,hd,hg⟩ := h
  exact ⟨d,hd,fun a ha hp =>
    hg a ha (fun f hf he hr => hp f hf he (hs f hf hr))⟩

theorem Play.multiple (h : Play M d R p) (hr : 0 < r) : Play M (d*r) R p :=
  fun a ha hp => h a ha fun f hf hg hs => hp f hf (hg.refine hr) hs

theorem Can.branch (hpay : Pays M E z) (hf : Patch c r b E f) (ht : R f)
    (hs : ∀ g, S g → R (g - (g (pick c)) • f))
    (hu : ∀ g, T g → R g ∧ StillAt g c b)
    (h₁ : Can M S p) (h₂ : Can M T q) : Can M R (blend z p q) := by
  obtain ⟨d,hd,h₁⟩ := h₁
  obtain ⟨e,he,h₂⟩ := h₂
  have hi := Nat.mul_pos hd he
  let _ : NeZero (d*e) := ⟨hi.ne'⟩
  have hm := h₂.multiple hd
  rw [Nat.mul_comm e] at hm
  refine ⟨d*e*r,Nat.mul_pos hi hf.pos,play_branch hpay hf ht ?_ hu (h₁.multiple he) hm⟩
  intro g _ hg h
  obtain ⟨k,hk⟩ := hg (pick c)
  exact ⟨k,by rw [← hk]; exact hs _ h⟩

theorem Can.combine (z : Chance) (h : Can M R p) (k : Can M R q) : Can M R (blend z p q) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,k⟩ := k
  refine ⟨d*e,Nat.mul_pos hd he,?_⟩
  intro a ha hv
  have hk := k.multiple hd
  rw [Nat.mul_comm e] at hk
  have hl := blend_mono z (h.multiple he a ha hv) (hk a ha hv)
  rw [blend_self] at hl
  exact le_trans (le_of_eq (by unfold blend; ring)) hl

theorem unpin (hpay : Pays M E z) (hf : Patch c r b E f) (hq : Admits R f) (hd : d ≤ b)
    (h : StillAt f c d) (he : f (pick c) = 1)
    (hs : Can M (fun g => R g ∧ StillAt g c d) p)
    (ht : Can M (fun g => R g ∧ Pin g c b) q) :
    Can M (fun g => R g ∧ Pin g c d) (blend z p q) := by
  refine Can.branch hpay hf ⟨hq.1,h,1,by simp [he]⟩ ?_ ?_ hs ht
  · intro g hg
    exact ⟨hq.2 _ hg.1 _,still_sub hg.2 h _,0,by simp [he]⟩
  intro g hg
  exact ⟨⟨hg.1,hg.2.shrink hd⟩,hg.2.1⟩

end QXY.Rough
