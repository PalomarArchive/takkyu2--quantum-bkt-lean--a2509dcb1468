module

public import QXY.AnchorValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend one shield across the next perimeter. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}

theorem extend_shield (hp : Pace m z w) (hz : Ratio z) (hw : Ratio w) (hm : r < m)
    (hf : Simple f) (hs : Slope f L) (hl : 0 ≤ L)
    (hg : Shield r (m-1) z L f g) {c : ℝ} (ha : Anchor m f c) :
    Shield r m w L f (extendAt m z w c f g) where
  grid x := by
    rw [extendAt]
    split
    · exact (hg.grid _).add ((hw.sub hz).mul ha.rat)
    exact hw.mul (hf x)
  rim x h := ite_eq_right (not_lt.mpr h)
  level x h := by
    have hh : lev (0:Plane) = 0 := sep_self _
    have hx := h.trans_lt hm
    have hh' : lev (0:Plane) < m := by omega
    simp only [extendAt,ite_eq_left hx,ite_eq_left hh',hg.level x h]
  range a b h x hx := by
    have hw := hp.source.trans hp.advance
    rw [extendAt]
    split
    next he =>
      obtain ⟨h₁,h₂⟩ := hg.range a b (fun y hy => h y (by omega)) x (by omega)
      obtain ⟨h₃,h₄⟩ := ha.inside _ _ h
      have h₅ := sub_nonneg.mpr hp.advance
      constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ h₅,mul_le_mul_of_nonneg_left h₄ h₅]
    exact ⟨mul_le_mul_of_nonneg_left (h _ hx).1 hw,mul_le_mul_of_nonneg_left (h _ hx).2 hw⟩
  slope x y h := by
    simp only [extendAt]
    split_ifs with hx hy hy
    · rw [add_sub_add_right_eq_sub]
      exact (hg.slope x y h).trans (mul_le_mul_of_nonneg_right (add_le_add_left hp.advance _) hl)
    · rw [abs_sub_comm]
      exact extend_slope hp ha hs hl hg (by rwa [sep_symm y x]) (le_of_not_gt hy) hx
    · exact extend_slope hp ha hs hl hg h (le_of_not_gt hx) hy
    rw [← mul_sub,abs_mul,abs_of_nonneg (hp.source.trans hp.advance)]
    exact (mul_le_mul_of_nonneg_left (near_cost hs hl h) (hp.source.trans hp.advance)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hl)
  cost := series_update hp (by omega) hg ha.price

abbrev Sheet := Plane → ℝ
abbrev Device := Sheet → Sheet

def Straight (U : Device) := ∀ (g f : Sheet) (a : ℝ), U (g-a • f) = U g-a • U f

theorem mean_sub (m : ℕ) [NeZero m] (g f : Sheet) (a : ℝ) :
    mean (circuit m (g-a • f)) = mean (circuit m g)-a*mean (circuit m f) := by
  simp only [mean,circuit,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
  ring

def Ready (r m : ℕ) (z : ℝ) :=
  Ratio z ∧ 0 ≤ z ∧ z < 1 ∧
    ∃ U, Straight U ∧ ∀ {f : Sheet} {L : ℝ}, Simple f → Slope f L → 0 ≤ L → Shield r m z L f (U f)

theorem Ready.first (m : ℕ) : Ready m m 0 :=
  ⟨ration_zero,le_rfl,zero_lt_one,fun _ _ => 0,by intro g f a; ext; simp,
    fun _ _ hl => Shield.empty hl _ _⟩

theorem Ready.extend (hz : Ready r (m-1) z) (hm : 3 ≤ m) (hr : r < m) :
    Ready r m (nextRatio m z) := by
  obtain ⟨ha,hb,hc,U,hu,hd⟩ := hz
  have ht := pace_next hm hb hc
  have : NeZero m := ⟨by omega⟩
  refine ⟨ha.next _,hb.trans ht.advance,ht.below,
    fun f => extendAt m z (nextRatio m z) (mean (circuit m f)) f (U f),?_,?_⟩
  · intro g f a
    ext x
    simp only [extendAt,mean_sub,hu g f a,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  intro f L hf hs hl
  exact extend_shield ht ha (ha.next _) hr hf hs hl (hd hf hs hl) (anchor_mean (by omega) hf)

theorem Ready.grow (hz : Ready r m z) (hm : 2 ≤ m) (hr : r ≤ m) (hh : m ≤ h) :
    ∃ w, Ready r h w ∧ reserve w*(2*h+1:ℝ)^3 ≤ reserve z*(2*m+1:ℝ)^3 := by
  induction h,hh using Nat.le_induction with
  | base => exact ⟨z,hz,le_rfl⟩
  | succ k hk ih =>
    obtain ⟨y,hy,h⟩ := ih
    have hv : 3 ≤ k+1 := by omega
    have hy' : Ready r (k+1-1) y := by simpa
    refine ⟨_,hy'.extend hv (by omega), (reserve_step hv hy.2.1).trans ?_⟩
    rwa [Nat.cast_add_one,show 2*((k:ℝ)+1)-1=2*k+1 by ring]

end QXY.Rings
