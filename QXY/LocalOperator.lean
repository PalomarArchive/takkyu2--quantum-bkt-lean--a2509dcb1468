module

public import QXY.FiniteTests
public import QXY.SamePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Composition of operators with a bounded range and bounded Dirichlet norm. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}

variable {M : Ground n} {R S T : Rules} {U V : Device} {k : ℕ} {t : Chance}
variable {D : ℕ} {K E : ℝ}

structure Control (n D : ℕ) (E K : ℝ) (U : Device) : Prop where
  ene : 0 ≤ E
  lip : 0 ≤ K
  law : Straight U
  rise : ∀ {p : ℤ} {f}, Usable n f → Lifted n p f → Lifted n p (U f)
  keep : ∀ {f}, Usable n f → Usable n (U f)
  cost : ∀ {f}, Usable n f → energy (curl n (U f)) ≤ E * energy (curl n f)
  slope : ∀ {f L}, Usable n f → 0 ≤ L → Slope f L → Slope (U f) (K*L)
  region : ∀ q : Bond n, ∃ X, Tight X D ∧ ∀ f, Usable n f →
    ConstantOn f X → curl n (U f) q = 0

theorem control_id (n : ℕ) : Control n 1 1 1 id where
  ene := zero_le_one
  lip := zero_le_one
  law := fun _ _ _ => rfl
  rise := fun _ h => h
  keep := fun h => h
  cost := fun _ => by simp
  slope := fun _ _ h => by simpa
  region q := by
    refine ⟨{left q,right q},?_,fun f _ h =>
      sub_eq_zero.mpr (h (left q) (by simp) (right q) (by simp))⟩
    have hh := (dual_ends q).1
    intro x hx y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rw [sep_self]; decide
    · exact hh
    · exact (sep_symm _ _).trans_le hh
    rw [sep_self]; decide

structure Adjust (A : Finset (Site n)) (r h : ℕ) (V : Device) : Prop where
  usable : ∀ {f}, Usable n f → Usable n (V f)
  level : ∀ {f}, Usable n f → ∀ c ∈ A, StillAt (V f) c r
  fixed : ∀ {f}, Usable n f → ∀ x, outside A h (project n x) → V f x = f x

theorem Adjust.keepPin (ha : Adjust A r h V) (hf : Usable n f)
    (hc : Pin f c m) (hs : ∀ v ∈ A, h+m ≤ dist c v) : Pin (V f) c m := by
  have he (x y) (hx : project n x = c) (hy : sep x y ≤ m) : V f y = f y := by
    refine ha.fixed hf y ?_
    intro v hv
    have h₁ := hs v hv
    have h₂ := dist_tri c (project n y) v
    rw [dist_symm (project n y) v] at h₂
    have := dist_le hx (show project n y = _ from rfl)
    omega
  refine ⟨fun x hx y hy => ?_,?_⟩
  · rw [he x y hx hy,he x x hx (by rw [sep_self]; omega),hc.1 x hx y hy]
  unfold Whole
  rw [he _ _ (project_pick c) (by rw [sep_self]; omega)]
  exact hc.2

theorem Control.advance (ha : Control n D E K U) (hc : Cap r h w)
    (hp : 0 < D) (hh : 2*h ≤ k) (hd : 2*h+D ≤ k+2)
    (hl : k < side n) (hs : Apart k A) {H : ℕ} (hr : D+2*h-1 ≤ H)
    (he : E*w^2 ≤ a) (hk : K*(1+2*w) ≤ b) :
    ∃ V, Adjust A r h V ∧ Control n H a b (U ∘ V) := by
  have h₀ := hc.gain
  have h₁ := hc.outer
  have hs' : Spaced A h := ⟨hh.trans_lt hl,fun _ hu _ hv h => hh.trans_lt (hs _ hu _ hv h)⟩
  obtain ⟨V,hv,hw⟩ := hc.install hs'
  have hm {f : Sheet} (hf : Usable n f) :
      ∃ G L, Simple (V f) ∧ Placed A r h w L f (V f) G ∧ 0 ≤ L ∧ Slope f L := by
    obtain ⟨L,hL,ht⟩ := hf.bound
    obtain ⟨G,hg,hp⟩ := hw hf.rat ht hL
    exact ⟨G,L,hg,hp,hL,ht⟩
  have ht {f : Sheet} (hf : Usable n f) : Usable n (V f) := by
    obtain ⟨_,_,hg,hp,hL,ht⟩ := hm hf
    obtain ⟨p,hf⟩ := hf.rise
    exact ⟨hg,⟨p,hp.lift hf⟩,_,by positivity,hp.slope hf ht hL h₀⟩
  refine ⟨V,⟨fun hf => ht hf,?_,?_⟩,
    (mul_nonneg ha.ene (sq_nonneg _)).trans he,
    (mul_nonneg ha.lip (by linarith)).trans hk,?_,?_,fun hf => ha.keep (ht hf),?_,?_,?_⟩
  · intro f hf c ha'
    obtain ⟨_,_,_,hh,_⟩ := hm hf
    obtain ⟨p,hf⟩ := hf.rise
    exact hh.pinned hf h₁.le ha'
  · intro f hf
    obtain ⟨_,_,_,hh,_⟩ := hm hf
    exact hh.fixed
  · intro g f a
    simp only [Function.comp_apply,hv g f a,ha.law (V g) (V f) a]
  · intro p f hf hl
    obtain ⟨_,_,_,hh,_⟩ := hm hf
    exact ha.rise (ht hf) (hh.lift hl)
  · intro f hf
    obtain ⟨_,_,_,hh,_⟩ := hm hf
    obtain ⟨p,hf'⟩ := hf.rise
    refine (ha.cost (ht hf)).trans
      ((mul_le_mul_of_nonneg_left (hh.cost hf' hs' h₀) ha.ene).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ => sq_nonneg _)
  · intro f L hf hl hs x y
    obtain ⟨_,_,hh⟩ := hw hf.rat hs hl
    obtain ⟨p,hf'⟩ := hf.rise
    have hv' := ha.slope (ht hf) (by positivity) (hh.slope hf' hs hl h₀) x y
    rw [← mul_assoc K] at hv'
    exact hv'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hl) (by positivity))
  intro q
  obtain ⟨X,hX,hq⟩ := ha.region q
  refine ⟨expand A X h,fun x hx y hy =>
    (expand_bound hd hl hs hX (by omega) hp x hx y hy).trans hr,?_⟩
  intro f hf hh
  obtain ⟨_,_,_,hg,_⟩ := hm hf
  obtain ⟨p,hf'⟩ := hf.rise
  exact hq _ (ht hf) (hg.constant hf' hh)

end QXY.Rings
