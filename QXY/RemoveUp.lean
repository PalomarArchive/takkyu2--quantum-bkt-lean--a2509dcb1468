module

public import QXY.SegmentBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deletion of an upward step. The only asymmetric correction compares the endpoint amplitudes. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {I : Type} {S T : Finset I} {u h x y : ℝ} {i j : I} {t w e : I → ℝ}


theorem extremal_pair {a d r : ℝ} (ha : 0 ≤ a) (hd : |d| ≤ x)
    (hx : a+x < 1) (hr : 0 ≤ r) (hu : r ≤ x-d) :
    logAmp (a-d) + logAmp (a+x) ≤ logAmp (a-d-r) + logAmp (a+x-r) := by
  rw [abs_le] at hd
  refine logAmp_pair (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) ?_ ?_
  · rw [abs_le]
    constructor <;> linarith [le_abs_self (a-d+(a+x))]
  rw [show a-d-r-(a+x-r)=a-d-(a+x) by ring]

def eraseCharge (t w : I → ℝ) (S : Finset I) (h : ℝ) (i : I) :=
  (∑ j ∈ prior t S i, (logAmp (w j+h)-logAmp (w j))) +
    (∑ j ∈ nextSet t S i, (logAmp (w j-h)-logAmp (w j))) - logAmp (w i)

theorem remove_up (s : Segment S (u-h*totalSign e S) h t e w) (hu : 0 ≤ u)
    (hx : u+h*S.card < 1) (hi : i ∈ S) (he : e i = 1) :
    eraseCharge t w S h i ≤ -logAmp (u+h*S.card)+
      (logAmp (u+h*totalSign e S)-logAmp (u-h*totalSign e S))/2 := by
  obtain ⟨h₁,h₂⟩ := s.both hi he
  have hw := logAmp_middle (z:=w i) h₁ h₂ (by ring)
  have hd : |h*totalSign e S| ≤ h*S.card := by
    rw [abs_mul,abs_of_nonneg s.hh]
    exact mul_le_mul_of_nonneg_left s.signs.bound s.hh
  have hr : 0 ≤ h*fall e (prior t S i) := mul_nonneg s.hh (s.signs.restrict (filter_subset _ _ :
    prior t S i ⊆ S)).fall_nn
  have hn : h*fall e (prior t S i) ≤ h*S.card - h*totalSign e S := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (s.signs.down (filter_subset _ _)) s.hh
  have hh := extremal_pair hu hd hx hr hn
  have hb : u-h*totalSign e S+2*h*totalSign e S+h*fall e (nextSet t S i) =
      u+h*S.card-h*fall e (prior t S i) := by
    have ht := fall_parts (e:=e) s.ht hi
    rw [he] at ht
    have hs : (S.card:ℝ)-totalSign e S = fall e (prior t S i) + fall e (nextSet t S i) :=
      by simpa only [sub_self,add_zero,show (S.card:ℝ)-totalSign e S=fall e S from rfl] using ht
    linarith only [congrArg (h*·) hs]
  have ht := s.cost_right hi he
  rw [hb,show u-h*totalSign e S+2*h*totalSign e S=u+h*totalSign e S by ring] at ht
  unfold eraseCharge
  linarith only [s.cost_left hi he,ht,hw,hh]

end QXY.Polar
