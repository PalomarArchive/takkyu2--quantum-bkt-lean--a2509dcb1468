module

public import QXY.Conditional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The simultaneous moment induction. Descendants remain separated from every other request. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {n j : ℕ} {a : Request n} {Q R C : List (Request n)}

structure Queues (j : ℕ) (Q R : List (Request n)) : Prop where
  next : Valid (j+1) Q
  old : Valid j R
  sep : ∀ a ∈ Q, ∀ b ∈ R, apart a b

theorem Queues.replace (h : Queues j (a::Q) R)
    (hv : Valid j C) (hc : ∀ c ∈ C, inside a c) : Queues j Q (C++R) := by
  obtain ⟨ha,hq⟩ := List.pairwise_cons.mp h.next.1
  refine ⟨⟨hq,fun z hz => h.next.2 z (List.mem_cons_of_mem _ hz)⟩,⟨?_,?_⟩,?_⟩
  · exact List.pairwise_append.mpr ⟨hv.1,h.old.1,fun c h₁ b h₂ =>
      (h.sep a (List.mem_cons_self ..) b h₂).move (hc c h₁)⟩
  · exact List.forall_mem_append.mpr ⟨hv.2,h.old.2⟩
  intro b hb c h₁
  rcases List.mem_append.mp h₁ with he|he
  · exact ((ha b hb).move (hc c he)).symm
  exact h.sep b (List.mem_cons_of_mem _ hb) c he

theorem Queues.single (h : Queues j (a::Q) R) {b : Request n}
    (hi : inside a b) (hb : b.1 ≤ j) : Queues j Q (b::R) := by
  refine h.replace (C := [b]) ⟨List.pairwise_singleton ..,by simpa only [List.forall_mem_singleton]⟩ ?_
  simpa using hi

theorem Queues.pair {x y : Site n} (h : Queues j ((j+1,x)::Q) R)
    (hy : y ∈ ringSites j x) : Queues j Q ((lag j,x)::(lag j,y)::R) := by
  obtain ⟨h₁,h₂,h₃⟩ := fork hy
  refine h.replace (C := [(lag j,x),(lag j,y)]) ⟨?_,?_⟩ ?_
  · simpa using h₃
  · simp [lag_le]
  simp [h₁,h₂]

theorem pay_site (W : Mean (History n)) (U : History n → ℝ) (x : Site n)
    {v : ℝ} (hv : 0 ≤ v)
    (h₁ : W (fun H => seen H (j,x) * U H) ≤ price j*v)
    (h₂ : ∀ y ∈ ringSites j x, W (fun H => seen H (lag j,x) * (seen H (lag j,y) * U H)) ≤
      price (lag j) * (price (lag j) * v)) :
    W (fun H => offspring j H x * U H) ≤ price (j+1)*v := by
  simp only [offspring,add_mul,sum_mul,mul_assoc,Mean.add,Mean.scale]
  rw [W.total (fun y H => seen H (lag j,x) * (seen H (lag j,y)*U H))]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ rare_pos.le) (sum_le_sum h₂)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (price_step (ring_size j x)) hv)

def Paid (j : ℕ) (W : Mean (History n)) :=
  ∀ Q, Valid j Q → W (fun H => request H Q) ≤ payment Q

theorem redeem {W : Mean (History n)} (hp : Paid j W) (h : Queues j Q R) :
    W (fun H => bundle j H Q * request H R) ≤ payment Q * payment R := by
  induction Q generalizing R with
  | nil => simpa using hp R h.old
  | cons a Q ih =>
    rcases a with ⟨i,x⟩
    have hi : i ≤ j+1 := h.next.2 (i,x) (List.mem_cons_self ..)
    rw [pay_cons,mul_assoc]
    have step : ∀ C, Queues j Q C →
        W (fun H => request H C * bundle j H Q) ≤ payment C * payment Q := by
      intro C hc
      simpa only [mul_comm] using ih hc
    rcases hi.eq_or_lt with hi|hi
    · subst i
      simp only [bundle_cons,ticket,ite_true]
      have h₁ := step _ (h.single (back j x) le_rfl)
      have h₂ := fun y hy => step _ (h.pair (y := y) hy)
      have hv := pay_site W (fun H => request H R * bundle j H Q) x
        (mul_nonneg (pay_nn R) (pay_nn Q)) (j := j)
        (by simpa only [req_cons,pay_cons,mul_assoc] using h₁)
        (fun y hy => by simpa only [req_cons,pay_cons,mul_assoc] using h₂ y hy)
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hv
    have hk := h.single (b := (i,x)) (by simp [inside]) (show i ≤ j by omega)
    simp only [bundle_cons,ticket,hi.ne,ite_false]
    simpa only [req_cons,pay_cons,mul_assoc,mul_comm,mul_left_comm] using ih hk

end QXY.Ray
