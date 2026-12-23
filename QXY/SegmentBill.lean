module

public import QXY.Subpath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact telescoping estimate for the cost of shifting every step in a segment by a half-increment. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {I : Type} {S T : Finset I} {u h x y : ℝ} {i j : I} {t w e : I → ℝ}


theorem billing_step {z a b v r : ℝ} (hh : 0 ≤ h) (hr : r = 1 ∨ r = -1)
    (hu : |u| < 1) (hv : |v| < 1) (hb : |b| < 1)
    (h₁ : z = u + h*r) (h₂ : v = u + 2*h*r) (h₃ : b = a - h*(1-r)) (hle : a ≤ u) :
    2*(logAmp (z+h)-logAmp z) ≤ logAmp v-logAmp u+2*(logAmp a-logAmp b) := by
  have he := logAmp_middle (z:=z) hu hv (by linarith)
  rcases hr with rfl|rfl
  · rw [show z+h = v by linarith,show b = a by linarith]
    linarith
  have hd := logAmp_down hu hb hh (by linarith)
  rw [show b+2*h = a by linarith,show u-2*h=v by linarith] at hd
  rw [show z+h=u by linarith]
  linarith

namespace Segment

theorem cost (s : Segment S u h t e w) :
    2 * ∑ i ∈ S, (logAmp (w i+h)-logAmp (w i)) ≤
      logAmp u+logAmp (u+2*h*totalSign e S)-2*logAmp (u-h*fall e S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp [totalSign,fall]; linarith
    obtain ⟨i,hi,hm⟩ := S.exists_max_image t hne
    have he := prior_last s.ht hi hm
    have ht := s.init i
    rw [he] at ht
    have hs : totalSign e S = totalSign e (S.erase i) + e i := by
      rw [totalSign,totalSign,sum_erase_add _ _ hi]
    have hf : fall e S = fall e (S.erase i)+(1-e i) := by
      unfold fall
      have hc : ((S.erase i).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one hi
      linarith
    have hm := s.mid i hi
    rw [he] at hm
    have hl : u-h*fall e (S.erase i) ≤ u+2*h*totalSign e (S.erase i) := by
      have hp := mul_nonneg s.hh ht.signs.rise_nn
      unfold rise at hp
      unfold fall
      linarith
    have hw := billing_step (z:=w i) (a:=u-h*fall e (S.erase i))
      s.hh (s.signs.all i hi) ht.terminal s.terminal s.basement
      (by linarith) (by rw [hs]; ring) (by rw [hf]; ring) hl
    rw [← add_sum_erase _ _ hi]
    linarith only [hw,ih _ (erase_ssubset hi) ht]

theorem cost_left (s : Segment S u h t e w) (hi : i ∈ S) (he : e i = 1) :
    2 * ∑ j ∈ prior t S i, (logAmp (w j+h)-logAmp (w j)) ≤
      logAmp u+logAmp (w i-h)-2*logAmp (u-h*fall e (prior t S i)) := by
  have hv := (s.init i).cost
  rwa [show u+2*h*totalSign e (prior t S i)=w i-h by rw [s.mid i hi,he]; ring] at hv

theorem cost_right (s : Segment S u h t e w) (hi : i ∈ S) (he : e i = 1) :
    2 * ∑ j ∈ nextSet t S i, (logAmp (w j-h)-logAmp (w j)) ≤
      logAmp (u+2*h*totalSign e S)+logAmp (w i+h)-
        2*logAmp (u+2*h*totalSign e S+h*fall e (nextSet t S i)) := by
  have hv := s.reflect.cost_left hi he
  rw [reverse_prior] at hv
  have hv' (a : ℝ) : logAmp (-a+h) = logAmp (a-h) := by
    rw [show -a+h=-(a-h) by ring,logAmp_neg]
  have ht (a b : ℝ) : logAmp (-a-b) = logAmp (a+b) := by
    rw [show -a-b=-(a+b) by ring,logAmp_neg]
  simpa only [Pi.neg_apply,hv',ht,logAmp_neg] using hv

end Segment

end QXY.Polar
