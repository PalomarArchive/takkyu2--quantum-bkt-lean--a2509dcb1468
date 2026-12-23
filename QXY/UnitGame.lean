module

public import QXY.TargetShift
public import QXY.Locked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A translation game for transport between a zero sector and two unit sectors. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n d r b : ℕ} {Z : Zone n} {c : Site n} {φ : Plane → ℝ} {p q : ℝ}

abbrev Rule (n : ℕ) := ℤ → Surface n → Prop

def Accept (Z : Zone n) (d : ℕ) (R : Rule n) (a : Stream n → ℝ) :=
  ∀ k f, lattice d f → R k f → Period a (via Z.P k f)

def Earn (Z : Zone n) (d : ℕ) (R : Rule n) (p : ℝ) :=
  ∀ a, Density Z.M.w a → Accept Z d R a →
    p * reward Z.budget * count Z.M.w Z.W a 0 ≤ score Z.M.w Z.W a

def Succeed (Z : Zone n) (R : Rule n) (p : ℝ) := ∃ d, 0 < d ∧ Earn Z d R p

variable {R S T : Rule n}

theorem Succeed.discard (Z : Zone n) (R : Rule n) (h : p ≤ 0) : Succeed Z R p := by
  refine ⟨1,by decide,fun a ha _ => ?_⟩
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg h (reward_pos _).le)
    (count_nn Z.M.pos ha Z.W 0)).trans (score_nn Z.M.pos ha Z.W)

theorem Succeed.mono (h : Succeed Z R p) (hp : q ≤ p) : Succeed Z R q := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,fun a ha hh => (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (reward_pos _).le)
    (count_nn Z.M.pos ha Z.W 0)).trans (h a ha hh)⟩

theorem Succeed.weaken (h : Succeed Z R p) (hr : ∀ k f, R k f → S k f) :
    Succeed Z S p := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,fun a ha hh => h a ha (fun k g hg he => hh k g hg (hr k g he))⟩

theorem Earn.multiple (h : Earn Z d R p) (hr : 0 < r) : Earn Z (d*r) R p :=
  fun a ha hp => h a ha fun k g hg hs => hp k g (Grid.refine hg hr) hs

theorem Succeed.combine (h : Succeed Z R p) (k : Succeed Z R q) :
    Succeed Z R (mix p q) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨e,he,k⟩ := k
  refine ⟨d*e,Nat.mul_pos hd he,?_⟩
  intro a ha hv
  have hk := k.multiple hd
  rw [Nat.mul_comm e] at hk
  have hl := mix_mono (h.multiple he a ha hv) (hk a ha hv)
  rw [mix_self] at hl
  exact le_trans (le_of_eq (by unfold mix; ring)) hl

theorem split_earn [NeZero d] (hf : Pulse c r b φ) (ht : R 0 (lower n φ))
    (hs : ∀ k g, S k g → R k (g-g c • lower n φ))
    (hu : ∀ k g, T k g → R k g ∧ Blank (via Z.P k g) c (b+1))
    (h₁ : Earn Z d S p) (h₂ : Earn Z d T q) : Earn Z (d*r) R (mix p q) := by
  intro a ha h
  have he : lattice (d*r) (lower n φ) := by
    rw [lattice,lift_lower hf.zero,Nat.mul_comm]
    exact hf.grid.refine (NeZero.pos d)
  have hper := h 0 _ he ht
  rw [via_zero,rot_lower hf.zero] at hper
  have hm : Smooth Z.M.w (curl n φ) cushion := boltz_smooth Z.M.soft hf.energy_le
  have hw : ∀ u : ℝ, Period Z.W (u • curl n φ) := fun u => by
    rw [← rot_lower hf.zero,← map_smul]
    exact Z.rotates _
  obtain ⟨v,hv,hc,hpass,hfail⟩ := tune d hm hper ha hw rare_small cushion_sq
  have hp : Accept Z d S (freed d (curl n φ) v a) := by
    intro k g hg hsg
    obtain ⟨l,hl⟩ := hg (pick c)
    rw [lift,project_pick] at hl
    have hx : lattice (d*r) (g-g c • lower n φ) := by
      have hh : lift (g-g c • lower n φ) = lift g - g c • φ := by
        change lift g - g c • lift (lower n φ) = _
        rw [lift_lower hf.zero]
      rw [lattice,hh,hl]
      exact Grid.residual hg hf.grid hf.pos l
    have h₃ := h k _ hx (hs k g hsg)
    rw [via_sub,rot_lower hf.zero,hl] at h₃
    exact freed_period hper d v _ l h₃
  have hq : Accept Z d T (held d Z.M.w (curl n φ) v a) := by
    intro k g hg htg
    obtain ⟨hsg,hg'⟩ := hu k g htg
    exact held_period d Z.M.pos v (h k _ (Grid.refine hg hf.pos) hsg)
      (fun x u => boltz_ratio Z.M.pot x _ _ (blank_disjoint hf hg') u)
  have h₃ := h₁ _ (freed_density d hm hper ha hv) hp
  have h₄ := h₂ _ (held_density d hm hper ha hc) hq
  rw [hpass] at h₃
  rw [hfail] at h₄
  rw [← score_split d hm hper ha hw v,mix]
  exact le_trans (le_of_eq (by ring)) (add_le_add h₃ h₄)

theorem Succeed.branch (hf : Pulse c r b φ) (ht : R 0 (lower n φ))
    (hs : ∀ k g, S k g → R k (g-g c • lower n φ))
    (hu : ∀ k g, T k g → R k g ∧ Blank (via Z.P k g) c (b+1))
    (h₁ : Succeed Z S p) (h₂ : Succeed Z T q) : Succeed Z R (mix p q) := by
  obtain ⟨d,hd,h₁⟩ := h₁
  obtain ⟨e,he,h₂⟩ := h₂
  have hi := Nat.mul_pos hd he
  let _ : NeZero (d*e) := ⟨hi.ne'⟩
  have hm := h₂.multiple hd
  rw [Nat.mul_comm e] at hm
  exact ⟨d*e*r,Nat.mul_pos hi hf.pos,split_earn hf ht hs hu (h₁.multiple he) hm⟩

end QXY.Dipole
