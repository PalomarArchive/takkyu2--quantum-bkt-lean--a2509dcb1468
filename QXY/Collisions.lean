module

public import QXY.Ranking
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exceptional probability for ties on a fixed finite set goes to zero. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

open Filter Topology

def distinct (l d : ℕ) := uniform (Times d l) (fun t => bit (Function.Injective t))

theorem distinct_eq (l d : ℕ) :
    distinct l d = ((ticks d).descFactorial l:ℝ) / (ticks d:ℝ)^l := by
  change (∑ t : Times d l, bit (Function.Injective t)) / (Fintype.card (Times d l):ℝ) = _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  congr 1
  have h : (∑ t : Times d l, bit (Function.Injective t)) =
      (Fintype.card {t : Times d l // Function.Injective t}:ℝ) := by
    rw [Fintype.card_subtype,← sum_boole]
    refine sum_congr rfl fun t _ => ?_
    by_cases he : Function.Injective t <;> simp [bit,he]
  rw [h,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin]

theorem distinct_limit (l : ℕ) : Tendsto (distinct l) atTop (𝓝 1) := by
  have hd : Tendsto ticks atTop atTop := tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  have hr : Tendsto (fun d => (ticks d:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  induction l with
  | zero =>
    simp [funext (distinct_eq 0)]
  | succ l ih =>
    have h : Tendsto (fun d => 1-(l:ℝ)/(ticks d:ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := (l:ℝ))).div_atTop hr)
    have h₁ := h.mul ih
    rw [mul_one] at h₁
    refine h₁.congr' ?_
    filter_upwards [hd.eventually (eventually_ge_atTop l)] with d hdl
    rw [distinct_eq,distinct_eq,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hdl,pow_succ]
    have ht := NeZero.pos (ticks d)
    field_simp

theorem distinct_average {l : ℕ} (f : (d : ℕ) → Times d l → ℝ) (v b : ℝ)
    (h : ∀ d t, 0 ≤ f d t) (hb : ∀ d t, f d t ≤ b)
    (he : ∀ d ≥ l, ∀ t, Function.Injective t → f d t = v) :
    Tendsto (fun d => uniform (Times d l) (f d)) atTop (𝓝 v) := by
  have h₁ : Tendsto (fun d => v * distinct l d) atTop (𝓝 v) := by
    simpa only [mul_one] using (distinct_limit l).const_mul v
  have h₂ : Tendsto (fun d => v*distinct l d + b*(1-distinct l d)) atTop (𝓝 v) := by
    simpa only [sub_self,mul_zero,add_zero] using
      h₁.add (((tendsto_const_nhds (x := (1:ℝ))).sub (distinct_limit l)).const_mul b)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [eventually_ge_atTop l] with d hd
    rw [distinct,← Mean.scale]
    refine Mean.mono _ fun t => ?_
    by_cases hx : Function.Injective t
    · rw [bit_true hx,mul_one,he d hd t hx]
    rw [bit_false hx,mul_zero]
    exact h d t
  filter_upwards [eventually_ge_atTop l] with d hd
  let E := uniform (Times d l)
  have g : ∀ t, f d t ≤ v*bit (Function.Injective t) + b*(1-bit (Function.Injective t)) := by
    intro t
    by_cases hx : Function.Injective t
    · rw [bit_true hx,he d hd t hx]; simp
    simpa only [bit_false hx,mul_zero,sub_zero,mul_one,zero_add] using hb d t
  refine (E.mono g).trans_eq ?_
  rw [E.add,E.scale,E.scale,E.sub,E.const]
  rfl

end QXY.Ray
