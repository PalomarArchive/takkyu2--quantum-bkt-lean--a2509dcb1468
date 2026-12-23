module

public import QXY.SiteTensor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Visiting each site in a cycle once in each direction, in any temporal order. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {n m : ℕ}

def pattern (m : ℕ) (x : Site n) (u : List (Arc n)) : Prop :=
  if x ∈ u.map src then
    if x ∈ u.map dst then
      localWord m x u = plus m * (plus m)ᵀ ∨ localWord m x u = (plus m)ᵀ * plus m
    else localWord m x u = (plus m)ᵀ
  else
    if x ∈ u.map dst then localWord m x u = plus m
    else localWord m x u = 1

theorem local_pattern (m : ℕ) (x : Site n) {u : List (Arc n)}
    (hs : (u.map src).Nodup) (hd : (u.map dst).Nodup) : pattern m x u := by
  induction u with
  | nil => simp [pattern, localWord]
  | cons a u ih =>
    rw [List.map_cons, List.nodup_cons] at hs hd
    have h := ih hs.2 hd.2
    rw [pattern] at h ⊢
    rw [show localWord m x (a::u) = localHop m x a * localWord m x u from rfl]
    simp only [List.map_cons, List.mem_cons]
    by_cases s : x = src a
    · subst x
      simp only [hs.1, ite_false] at h
      by_cases p : src a ∈ u.map dst <;>
        simp [p] at h <;> simp [p, h, src_ne_dst, local_src]
    by_cases d : x = dst a
    · subst x
      simp only [hd.1, ite_false] at h
      by_cases p : dst a ∈ u.map src <;>
        simp [p] at h <;> simp [p, s, h, local_dst]
    simpa only [s, d, false_or, local_away m x a d s, one_mul] using h

theorem closed_route {P : Finset (Site n)} {u : List (Arc n)}
    (hs : (u.map src).Nodup) (hd : (u.map dst).Nodup)
    (es : ∀ x, x ∈ u.map src ↔ x ∈ P) (ed : ∀ x, x ∈ u.map dst ↔ x ∈ P) (m : ℕ) :
    (Fintype.card (State m n) : ℝ) ≤ (chain m u).trace * ((m : ℝ)+2)^P.card := by
  let d := (m : ℝ)+2
  have hp (x : Site n) : d ≤ (localWord m x u).trace * (if x ∈ P then d else 1) := by
    have h := local_pattern m x hs hd
    simp only [pattern, es, ed] at h
    split
    · next hx =>
      rw [ite_eq_left hx, ite_eq_left hx] at h
      refine le_mul_of_one_le_left (by unfold d; positivity) ?_
      rcases h with h|h
      · rw [h]; exact plus_trace m
      · rw [h, trace_mul_comm]; exact plus_trace m
    · next hx =>
      rw [ite_eq_right hx, ite_eq_right hx] at h
      rw [h, trace_one, Fintype.card_fin, mul_one, Nat.cast_add, Nat.cast_ofNat]
  have h := Finset.prod_le_prod₀ (s := univ) (fun _ _ => show 0 ≤ d by unfold d; positivity)
    (fun x _ => hp x)
  rw [prod_const, card_univ, prod_mul_distrib, ← prod_filter, filter_mem_eq_inter,
    univ_inter, prod_const, ← chain_trace, card_site] at h
  rw [card_state, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  exact h

end QXY
