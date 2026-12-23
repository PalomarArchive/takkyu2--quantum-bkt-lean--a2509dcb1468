module

public import QXY.SpinWord
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Reduction to diagonal words without a decomposition into irreducible representations.
At fixed length adjacent swaps cost only shorter words. Commuting one raising or
lowering letter past an extra Cartan generator then lowers the off-diagonal count. -/

@[expose] public section
noncomputable section

open Classical

namespace QXY

variable {t : List Letter → ℂ} {N : ℕ}

theorem CyclicWord.perm_aux (h : CyclicWord t) (hz : ∀ u : List Letter, u.length < N → t u = 0)
    {u v : List Letter} (hp : u.Perm v) (p : List Letter) (hl : (p ++ u).length = N) :
    t (p ++ u) = t (p ++ v) := by
  induction hp generalizing p with
  | nil => rfl
  | cons x _ ih =>
    simpa using ih (p ++ [x]) (by simpa using hl)
  | swap x y u =>
    apply sub_eq_zero.mp
    rw [h.swap, hz _ (by simp only [List.length_append,List.length_cons] at *; omega), mul_zero]
  | trans hp _ ih ih' =>
    exact (ih p hl).trans (ih' p (by simpa only [List.length_append, ← hp.length_eq] using hl))

theorem CyclicWord.perm (h : CyclicWord t) (hz : ∀ u : List Letter, u.length < N → t u = 0)
    {u v : List Letter} (hp : u.Perm v) (hl : u.length = N) :
    t u = t v := h.perm_aux hz hp [] hl

theorem coeff_axis (a : Letter) : coefficient a (axisZ a) = spinCharge a.2 := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [coefficient,axisZ,coeffGen]

theorem coeff_other {a b : Letter} (ha : a.2 ≠ .z) (hb : b ≠ axisZ a)
    (hc : coefficient a b ≠ 0) :
    weightGen a.2 = 1 ∧ weightGen b.2 = 1 ∧ weightGen (bracket a b).2 = 0 := by
  have hi : a.1 = b.1 := by by_contra hn; simp [coefficient,hn] at hc
  have h : b.2 ≠ .z := fun e => hb (Prod.ext hi.symm e)
  rw [bracket, ite_eq_right ha, ite_eq_right h]
  exact ⟨by cases he : a.2 <;> simp_all [weightGen],
    by cases he : b.2 <;> simp_all [weightGen],rfl⟩

theorem CyclicWord.sweep (h : CyclicWord t) (hz : ∀ u : List Letter, u.length < N → t u = 0)
    {a : Letter} (ha : a.2 ≠ .z) {w : List Letter} (hl : (a::w).length = N)
    (hd : ∀ u : List Letter, u.length = N → degree u < degree (a::w) → t u = 0)
    (p q : List Letter) (hp : (p ++ q).Perm (axisZ a :: w)) :
    t (p ++ a::q) - t (p ++ q ++ [a]) = (q.count (axisZ a) : ℂ) * spinCharge a.2 * t (a::w) := by
  induction q generalizing p with
  | nil => simp
  | cons b q ih =>
    have hh := ih (p ++ [b]) (by simpa using hp)
    simp only [List.append_assoc, List.singleton_append] at hh
    have hs := h.swap p a b q
    have hlen := hp.length_eq
    have hdeg := degree_perm hp
    simp only [List.length_append, List.length_cons] at hlen hl
    simp only [degree_append,degree_cons] at hdeg
    have ee : t (p ++ a::b::q) - t (p ++ b::a::q) =
        if b = axisZ a then spinCharge a.2 * t (a::w) else 0 := by
      rw [hs]
      split
      · next e =>
        subst b
        rw [coeff_axis, show bracket a (axisZ a) = a by simp [bracket,ha,axisZ]]
        have hw := (List.perm_middle.symm.trans hp).cons_inv
        have ht := List.perm_middle.trans (hw.cons a)
        rw [h.perm hz ht (by simp only [List.length_append,List.length_cons]; omega)]
      · next hb =>
        by_cases hc : coefficient a b = 0
        · rw [hc,zero_mul]
        obtain ⟨e,f,g⟩ := coeff_other ha hb hc
        rw [hd, mul_zero]
        · simp only [List.length_append,List.length_cons]; omega
        simp only [degree_append,degree_cons,g,e]
        change degree p + (weightGen b.2 + degree q) = 0 + degree w at hdeg
        omega
    simp only [List.count_cons, beq_iff_eq, List.append_assoc]
    by_cases hb : b = axisZ a <;> simp only [hb,ite_true,ite_false,Nat.cast_add,
      Nat.cast_zero,Nat.cast_one] at ee hh ⊢ <;> linear_combination ee + hh

theorem CyclicWord.vanish (h : CyclicWord t)
    (h0 : ∀ u : List Letter, (∀ a ∈ u, a.2 = .z) → t u = 0) (w : List Letter) : t w = 0 := by
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    have hz (u : List Letter) (hl : u.length < n) : t u = 0 := ih _ hl u rfl
    generalize hd : degree w = d
    induction d using Nat.strong_induction_on generalizing w with
    | ind d dd =>
      by_cases he : ∀ a ∈ w, a.2 = .z
      · exact h0 w he
      obtain ⟨a,hna⟩ := not_forall.mp he
      obtain ⟨hw,ha⟩ := not_imp.mp hna
      obtain ⟨p,q,rfl⟩ := List.append_of_mem hw
      have hp : (p ++ a :: q).Perm (a :: (p++q)) := List.perm_middle
      rw [h.perm hz hp hn]
      have hl := hp.length_eq.symm.trans hn
      have hs := h.sweep hz ha hl (fun u hu hdu => dd _ (by
        rw [← hd, degree_perm hp]; exact hdu) u hu rfl)
        [] (axisZ a :: (p++q)) (List.Perm.refl _)
      simp only [List.nil_append, h.cycle a (axisZ a :: (p++q)), sub_self] at hs
      have hc : 0 < (axisZ a :: (p++q)).count (axisZ a) := List.count_pos_iff.mpr (by simp)
      have ht : spinCharge a.2 ≠ 0 := by
        cases e : a.2 <;> first | exact (ha e).elim | norm_num [spinCharge]
      exact (mul_eq_zero.mp hs.symm).resolve_left (mul_ne_zero (by exact_mod_cast hc.ne') ht)

theorem CyclicWord.ext {s : List Letter → ℂ} (h : CyclicWord t) (g : CyclicWord s)
    (h0 : ∀ u : List Letter, (∀ a ∈ u, a.2 = .z) → t u = s u) (w : List Letter) :
    t w = s w :=
  sub_eq_zero.mp ((h.sub g).vanish (fun u hu => sub_eq_zero.mpr (h0 u hu)) w)

end QXY
