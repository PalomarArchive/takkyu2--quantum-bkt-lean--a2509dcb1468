module

public import QXY.Filling
public import QXY.ChannelSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of all prefixes, including the levels at a diagonal clock or a final shot. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {n m d ν : ℕ} {p : Settings} {s r : Script n d} {x : Site n}
  {σ τ : State m n} {q : Shot n} {v : ℝ}

def inBand (p : Settings) (ν : ℕ) (v : ℝ) := |v-ν| ≤ margin p ν

def usable (p : Settings) (ν : ℕ) (σ τ : State m n) (x : Site n) :=
  inBand p ν (σ x).val ∧ |((τ x).val:ℝ) - (σ x).val| ≤ 8*(p.T:ℝ)

def Tube (p : Settings) (x : Site n) (s : Script n d) :=
  Straight p.T x s ∧ |delta x s| ≤ 8*(p.T:ℝ)+1

theorem kick_abs (x : Site n) (q : Shot n) : |kick x q| ≤ 1 := by
  rcases q with _|⟨a,b⟩
  · simp [kick]
  rw [kick,abs_le]
  constructor <;> linarith [bit_nn (x=a),bit_le (x=a),bit_nn (x=b),bit_le (x=b)]

theorem tube_of_balance (hb : balanced σ τ q s) (he : usable p ν σ τ x)
    (hs : Straight p.T x s) : Tube p x s := by
  refine ⟨hs,?_⟩
  have hh := he.2
  have hg := kick_abs x q
  rw [abs_le] at hh hg ⊢
  constructor <;> linarith [hb x]

theorem few_tube (p : Settings) (hf : Few p.K x s) : Tube p x s := by
  refine ⟨hf.straight p.order,hf.delta_le.trans ?_⟩
  linarith [show (p.K:ℝ) ≤ p.T by exact_mod_cast p.order]

theorem tube_prefix (h : Tube p x s) {e : Event (Glyph n)} (ht : 0 ≤ e.time)
    (hu : e.time < 1) : |previous x s e| ≤ 16*((p.T:ℝ)+1) := by
  have he : |previous x s e - delta x s * e.time| ≤ 8*((p.T:ℝ)+1) := by
    rw [previous,delta,sum_mul,← sum_sub_distrib]
    simp only [mul_assoc,← mul_sub]
    refine incident_abs x _ (by positivity) ?_
    intro a ha
    have h₀ := prefix_error (I:=Glyph n) (u:=e) (Sum.inl a) (h.1 a ha) ht hu
    exact h₀
  have hh : |delta x s * e.time| ≤ 8*(p.T:ℝ)+1 := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu.le).trans h.2
  rw [abs_le] at he hh ⊢
  constructor <;> linarith

theorem tube_levels (h : Tube p x s) (v : ℝ) (r : Slot d) (i : Fin r.1) :
    |levels x s v r i - v| ≤ rangeSize p := by
  rw [levels,add_sub_cancel_left,rangeSize]
  exact (tube_prefix h (e:=⟨stamp r i,.inr x,i.val⟩) (stamp_nn r i) (stamp_lt r i)).trans
    (by linarith [Nat.cast_nonneg (α:=ℝ) p.T])

theorem tube_hop (h : Tube p x s) (v : ℝ) (a : Arc n) (r : Slot d) (i : Fin r.1) :
    |v + previous x s ⟨stamp r i,.inl a,i.val⟩ + bit (x=src a) - v| ≤ rangeSize p := by
  have he := tube_prefix h (e:=⟨stamp r i,.inl a,i.val⟩) (stamp_nn r i) (stamp_lt r i)
  rw [rangeSize]
  rw [abs_le] at he ⊢
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p.T,bit_nn (x=src a),bit_le (x=src a)]

theorem prev_agree (h : Agree x s r) (e : Event (Glyph n)) :
    previous x s e = previous x r e := by
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : hit x a
  · rw [h a ha]
  rw [jump_zero ha,zero_mul,zero_mul]

theorem visit_agree (m ν : ℕ) (t v a : ℝ) (h : Agree x s r) :
    visits m ν t x s v a none = visits m ν t x r v a none := by
  have he (b : Arc n) : hopTrail m ν x s v b (s b) = hopTrail m ν x r v b (r b) := by
    by_cases hb : hit x b
    · rw [h b hb]
      simp only [hopTrail,prev_agree h]
    simp [hopTrail,hopValue,hb]
  simp only [visits,adjusted,tipFactor,flight,he,residence,pause,prev_agree h]

end QXY.Bose
