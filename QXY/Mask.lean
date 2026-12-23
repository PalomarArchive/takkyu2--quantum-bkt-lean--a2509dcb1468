module

public import QXY.ScriptFlow
public import QXY.Labels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Free clocks factor out exactly after fixing the set of residual labels. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n d : ℕ} {x : Site n} {B : Finset (Site n)} {a : Arc n}

theorem clear_away (hx : x ∈ B) (ha : hit x a) : ¬Clear B a.1 := by
  rcases a with ⟨e,i⟩
  cases i <;> simp only [hit,src,dst,ite_true,Bool.false_eq_true,ite_false] at ha <;>
    rcases ha with rfl|rfl <;> simp [Clear,hx]

theorem strip_agree (hx : x ∈ B) (s : Script n d) : Agree x s (strip B s) :=
  fun _ ha => (ite_eq_right (clear_away hx ha)).symm

def label (p : Settings) (σ τ : State m n) (B : Finset (Site n)) (s : Script n d) (x : Site n) :=
  if x ∈ B then bad p σ τ x s else good p σ τ x s

def paint (p : Settings) (σ τ : State m n) (B : Finset (Site n)) (s : Script n d) :=
  ∏ x, label p σ τ B s x

def showing (p : Settings) (σ τ : State m n) (B : Finset (Site n)) (s : Script n d) :=
  law p.t s * paint p σ τ B s * bit (Fits σ τ s)

variable (p : Settings) (σ τ : State m n) (B : Finset (Site n)) (s : Script n d)

theorem paint_nn : 0 ≤ paint p σ τ B s := by
  apply prod_nonneg
  intro x _
  rw [label]
  split
  · exact bad_nn ..
  exact good_nn ..

theorem paint_le : paint p σ τ B s ≤ 1 := by
  refine prod_le_one₀ ?_ ?_
  · intro x _
    rw [label]
    split
    · exact bad_nn ..
    exact good_nn ..
  intro x _
  rw [label]
  split
  · exact (bad_le ..).trans (path_le ..)
  rw [good]
  exact (mul_le_of_le_one_left (prod_nonneg (fun _ _ => offer_nn ..)) (bit_le _)).trans
    (prod_le_one₀ (fun _ _ => offer_nn ..) fun _ _ => offer_le ..)

theorem show_weight (d : ℕ) : Weight (showing (d := d) p σ τ B) :=
  ((law_weight p.positive.le d).test (paint_nn p σ τ B) (paint_le p σ τ B)).mask _

theorem offer_empty (x : Site n) (a : Arc n) (d : ℕ) :
    offer p m x (σ x).val a (emptySlot d) = 1 := by
  have he : (emptySlot d).1 ≤ p.T := Nat.zero_le _
  rw [offer,thin_small he]
  simp [penalty,emptySlot]

def share (x : Site n) (a : Arc n) :=
  if Clear B a.1 then offer p m x (σ x).val a (s a) else 1

theorem label_strip (x : Site n) :
    label p σ τ B s x = label p σ τ B (strip B s) x * ∏ a, share p σ B s x a := by
  by_cases hx : x ∈ B
  · have he (a : Arc n) : share p σ B s x a = 1 := by
      by_cases ha : hit x a
      · rw [share,ite_eq_right (clear_away hx ha)]
      simp [share,offer,ha]
    simp only [label,hx,ite_true,he,prod_const_one,mul_one]
    exact bad_congr p σ τ (strip_agree hx s)
  rw [label,label,ite_eq_right hx,ite_eq_right hx,good,good,mul_assoc,← prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun a _ => ?_)
  by_cases ha : Clear B a.1
  · rw [share,strip,ite_eq_left ha,ite_eq_left ha,offer_empty,one_mul]
  rw [share,strip,ite_eq_right ha,ite_eq_right ha,mul_one]

def profiles : Channels n where
  B := B
  t e := p.t*baseAmp p m (σ e.1).val*baseAmp p m (σ (tip e)).val
  ε := p.ε
  wide _ := p.wide (base_lower ..) (base_lower ..)

def onArc (a : Arc n) (r : Slot d) :=
  if Clear B a.1 then clock ((profiles p σ B).t a.1) r * thin p.ε p.T r else clock p.t r

theorem offer_prod (a : Arc n) (r : Slot d) :
    (∏ x, offer p m x (σ x).val a r) =
      baseAmp p m (σ a.1.1).val ^ r.1 * baseAmp p m (σ (tip a.1)).val ^ r.1 *
        thin p.ε p.T r := by
  have hn : a.1.1 ≠ tip a.1 := src_ne_dst (a.1,false)
  have hh (x : Site n) : hit x a ↔ x = a.1.1 ∨ x = tip a.1 := by
    rcases a with ⟨e,i⟩
    cases i <;> simp [hit,src,dst,or_comm]
  let f (x : Site n) := baseAmp p m (σ x).val ^ r.1 * Real.sqrt (thin p.ε p.T r)
  have he (x : Site n) : offer p m x (σ x).val a r =
      (if a.1.1 = x then f x else 1) * (if tip a.1 = x then f x else 1) := by
    rw [offer,hh]
    by_cases hx : x = a.1.1
    · subst x; simp [hn.symm,f]
    by_cases hy : x = tip a.1
    · subst x; simp [hn,f]
    simp [hx,hy,Ne.symm hx,Ne.symm hy]
  simp only [he,prod_mul_distrib,Fintype.prod_ite_eq,f]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (thin_nn ..)]

theorem clock_offer (a : Arc n) :
    clock p.t (s a) * (∏ x, share p σ B s x a) = onArc p σ B a (s a) := by
  by_cases ha : Clear B a.1
  · simp only [share,onArc,ha,ite_true,offer_prod,profiles,clock,poisson,mul_pow]
    ring
  simp [share,onArc,ha]

def activeLaw := ∏ a, onArc p σ B a (s a)

theorem strip_identity :
    law p.t s * paint p σ τ B s =
      activeLaw p σ B s * paint p σ τ B (strip B s) := by
  rw [paint]
  conv_lhs => arg 2; arg 2; ext x; rw [label_strip]
  rw [prod_mul_distrib,prod_comm (f := share p σ B s),← paint,mul_left_comm,
    law,← prod_mul_distrib]
  simp only [clock_offer,activeLaw,mul_comm]

end QXY.Ray
