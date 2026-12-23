module

public import QXY.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restrict the path to a prefix or reflect and reverse it for a suffix. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray

variable {I : Type} {S T : Finset I} {u h x y : ℝ} {i j : I} {t w e : I → ℝ}


theorem reverse_prior (t : I → ℝ) (S : Finset I) (i : I) :
    prior (-t) S i = nextSet t S i := by simp [prior,nextSet]

theorem prior_last (ht : Set.InjOn t S) (hi : i ∈ S) (hm : ∀ j ∈ S, t j ≤ t i) :
    prior t S i = S.erase i := by
  ext j
  rw [prior,mem_filter,mem_erase]
  exact ⟨fun hj => ⟨fun h => hj.2.ne (congrArg t h),hj.1⟩,
    fun hj => ⟨hj.2,(hm j hj.2).lt_of_ne (fun h => hj.1 (ht hj.2 hi h))⟩⟩

theorem fall_parts (ht : Set.InjOn t S) (hi : i ∈ S) :
    fall e S = fall e (prior t S i) + (1-e i) + fall e (nextSet t S i) := by
  have h := sign_parts (e:=fun _ => 1) ht hi
  simp only [totalSign,sum_const,nsmul_eq_mul,mul_one] at h
  unfold fall
  rw [sign_parts ht hi,h]
  ring

namespace Segment

theorem init (s : Segment S u h t e w) (i : I) : Segment (prior t S i) u h t e w := by
  have hs : prior t S i ⊆ S := filter_subset _ _
  refine ⟨s.hh,s.ht.mono (by simpa using hs),s.signs.restrict hs,?_,?_,?_⟩
  · intro j hj
    have hx : prior t (prior t S i) j = prior t S j := by
      ext l
      simp only [prior,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (mem_filter.mp hj).2⟩,h.2⟩⟩
    rw [hx,s.mid j (hs hj)]
  · linarith only [s.lo,mul_le_mul_of_nonneg_left (s.signs.down hs) s.hh]
  linarith only [s.hi,mul_le_mul_of_nonneg_left (s.signs.up hs) s.hh]

theorem reflect (s : Segment S u h t e w) :
    Segment S (-(u+2*h*totalSign e S)) h (-t) e (-w) := by
  refine ⟨s.hh,fun _ hx _ hy eq => s.ht hx hy (neg_inj.mp eq),s.signs,?_,?_,?_⟩
  · intro i hi
    rw [Pi.neg_apply,s.mid _ hi,reverse_prior,sign_parts s.ht hi]
    ring
  · have h := s.hi
    unfold rise at h
    unfold fall
    linarith
  have h := s.lo
  unfold fall at h
  unfold rise
  linarith

theorem terminal (s : Segment S u h t e w) : |u+2*h*totalSign e S| < 1 := by
  have h := s.lo
  have h' := s.hi
  have hn := mul_nonneg s.hh s.signs.rise_nn
  have hp := mul_nonneg s.hh s.signs.fall_nn
  unfold rise at h' hn
  unfold fall at h hp
  rw [abs_lt]
  constructor <;> linarith

theorem basement (s : Segment S u h t e w) : |u-h*fall e S| < 1 := by
  rw [abs_lt]
  refine ⟨s.lo,?_⟩
  linarith [s.hi,mul_nonneg s.hh s.signs.rise_nn,mul_nonneg s.hh s.signs.fall_nn]

theorem both (s : Segment S u h t e w) (hi : i ∈ S) (he : e i = 1) :
    |w i-h| < 1 ∧ |w i+h| < 1 := by
  have hv := (s.init i).terminal
  rw [show u+2*h*totalSign e (prior t S i)=w i-h by rw [s.mid i hi,he]; ring] at hv
  have h' := (s.reflect.init i).terminal
  rw [reverse_prior,show -(u+2*h*totalSign e S)+2*h*totalSign e (nextSet t S i)=-(w i+h) by
    rw [sign_parts s.ht hi,s.mid i hi,he]; ring,abs_neg] at h'
  exact ⟨hv,h'⟩

end Segment

end QXY.Polar
