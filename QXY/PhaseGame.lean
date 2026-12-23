module

public import QXY.Pulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Composition of finite translations through a tree of constrained height functions. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j d r b : ℕ} {c : Site n} {f g : Plane → ℝ}

theorem Grid.refine (hf : Grid d f) {r : ℕ} (hr : 0 < r) : Grid (d*r) f := by
  intro x
  obtain ⟨k,hk⟩ := hf x
  refine ⟨k*r,?_⟩
  rw [hk,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have : (0:ℝ) < r := by exact_mod_cast hr
  rw [mul_div_mul_right _ _ this.ne']

theorem Grid.residual (hf : Grid d f) (hg : Grid r g) (hr : 0 < r) (k : ℤ) :
    Grid (d*r) (f-((k:ℝ)/d) • g) := by
  intro x
  obtain ⟨i,hi⟩ := hf.refine hr x
  obtain ⟨l,hl⟩ := hg x
  refine ⟨i-k*l,?_⟩
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hi,hl,div_mul_div_comm,
    Int.cast_sub,Int.cast_mul,Nat.cast_mul,sub_div]

theorem Direction.sub_zero (hf : Direction n f) (hg : Lifted n 0 g) (u : ℝ) :
    Direction n (f-u • g) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p,fun x v hv => ?_⟩
  simp only [Pi.sub_apply,Pi.smul_apply,hp x v hv,hg x v hv,Int.cast_zero,zero_mul,zero_div,add_zero]
  abel

def mix (x y : ℝ) := (1-rare)*x + rare*y

theorem mix_self (x : ℝ) : mix x x = x := by unfold mix; ring

theorem mix_mono {x y a b : ℝ} (h : x ≤ y) (k : a ≤ b) : mix x a ≤ mix y b :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr rare_small))
    (mul_le_mul_of_nonneg_left k rare_pos.le)

structure Medium (n : ℕ) where
  pot : Bond n → ℝ → ℝ
  soft : ∀ i, Soft (pot i)
  shift : ℝ

def Medium.w (M : Medium n) := boltz M.pot
def Medium.W (M : Medium n) (x : Stream n) := flux n x + M.shift

theorem Medium.pos (M : Medium n) (x : Stream n) : 0 < M.w x := Real.exp_pos _

theorem Medium.shift_zero (M : Medium n) (hf : Lifted n 0 f) (u : ℝ) :
    Period M.W (u • curl n f) := by
  intro x
  simp [Medium.W,map_add,map_smul,flux_curl hf]

abbrev Rules := (Plane → ℝ) → Prop

def Allows (n d : ℕ) (R : Rules) (a : Stream n → ℝ) :=
  ∀ f, Direction n f → Grid d f → R f → Period a (curl n f)

def Game (M : Medium n) (d : ℕ) (R : Rules) (p : ℝ) :=
  ∀ a, Density M.w a → Allows n d R a → p * count M.w M.W a 0 ≤ score M.w M.W a

variable {M : Medium n} {R S T : Rules} {p q : ℝ}

theorem Game.stronger (h : Game M d R p) (hs : ∀ f, R f → S f) :
    Game M d S p := fun a ha h₁ => h a ha (fun f hf hg hr => h₁ f hf hg (hs f hr))

theorem game_zero (M : Medium n) (d : ℕ) (R : Rules) : Game M d R 0 := by
  intro a ha _
  rw [zero_mul]
  exact score_nn M.pos ha M.W

theorem game_end (M : Medium n) (r : Roads n j) (h : ∀ f, Flat r f → R f) :
    Game M (side n) R 1 := by
  intro a ha hp
  have ht := hp (ramp r) ⟨1,ramp_lifted _⟩ (ramp_grid r) (h _ (ramp_flat r))
  have hw : ∀ x, M.W (x+curl n (ramp r)) = M.W x + 1 := by
    intro x
    rw [Medium.W,Medium.W,map_add,flux_curl (ramp_lifted r),Int.cast_one]
    ring
  have h₁ := unit_winding ha (boltz_smooth M.soft (ramp_energy r)) ht hw
  exact le_trans (mul_le_mul_of_nonneg_right cushion_big (count_nn M.pos ha M.W 0)) h₁

theorem game_branch [NeZero d] (hf : Pulse c r b f) (ht : R f)
    (hs : ∀ g, Direction n g → Grid d g → S g → ∃ k : ℤ, R (g-((k:ℝ)/d) • f))
    (hu : ∀ g, T g → R g ∧ StillAt g c (b+1))
    (h₁ : Game M d S p) (h₂ : Game M d T q) :
    Game M (d*r) R (mix p q) := by
  intro a ha h
  have hr := hf.grid.refine (NeZero.pos d)
  rw [Nat.mul_comm r] at hr
  have hper := h f ⟨0,hf.zero⟩ hr ht
  have hm : Smooth M.w (curl n f) cushion := boltz_smooth M.soft hf.energy_le
  have hw := M.shift_zero hf.zero
  obtain ⟨v,hv,hc,hpass,hfail⟩ := tune d hm hper ha hw rare_small cushion_sq
  have hp : Allows n d S (freed d (curl n f) v a) := by
    intro g hg he hsg
    obtain ⟨k,hk⟩ := hs g hg he hsg
    have h₃ := h _ (hg.sub_zero hf.zero _) (he.residual hf.grid hf.pos k) hk
    rw [map_sub,map_smul] at h₃
    exact freed_period hper d v _ k h₃
  have hq : Allows n d T (held d M.w (curl n f) v a) := by
    intro g hg he htg
    obtain ⟨hsg,hg'⟩ := hu g htg
    exact held_period d M.pos v (h _ hg (he.refine hf.pos) hsg)
      (fun x u => boltz_ratio M.pot x _ _ (hf.disjoint hg') u)
  have h₃ := h₁ _ (freed_density d hm hper ha hv) hp
  have h₄ := h₂ _ (held_density d hm hper ha hc) hq
  rw [hpass] at h₃
  rw [hfail] at h₄
  rw [← score_split d hm hper ha hw v,mix]
  exact le_trans (le_of_eq (by ring)) (add_le_add h₃ h₄)

end QXY.Ray
