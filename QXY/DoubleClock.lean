module

public import QXY.LayerRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two independent families of clocks, with a single common ordering including ties. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open Matrix QXY.Ray

variable {n m d ν : ℕ} {u : Site n → ℝ}

abbrev Rings (n d : ℕ) := Schedule d (Site n)

def both (s : Script n d) (r : Rings n d) : Schedule d (Glyph n) := Sum.elim s r

def merge (n d : ℕ) : Script n d × Rings n d ≃ Schedule d (Glyph n) where
  toFun z := both z.1 z.2
  invFun a := (fun e => a (.inl e),fun x => a (.inr x))
  left_inv _ := rfl
  right_inv a := by funext i; rcases i with _|_ <;> rfl

def previous (x : Site n) (s : Script n d) (e : Event (Glyph n)) :=
  ∑ a, jump x a * (earlier (.inl a) (s a) e:ℝ)

theorem displacements (x : Site n) (s : Script n d) (r : Rings n d) :
    displacement x (timeList (both s r)) = delta x s := by
  simp only [displacement,timeList_sum,toEvent,Fintype.sum_sum_type,both,Sum.elim_inl,
    Sum.elim_inr,jumpAt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,
    add_zero,delta,counts,mul_comm]

theorem offsets (x : Site n) (s : Script n d) (r : Rings n d) (e : Event (Glyph n)) :
    offset x (timeList (both s r)) e = previous x s e := by
  rw [offset,timeList_sum,previous,Fintype.sum_sum_type]
  change ((∑ a, ∑ i : Fin (s a).1, if Event.mk (stamp (s a) i) (.inl a) i.val < e
    then jump x a else 0) + ∑ y, ∑ i : Fin (r y).1,
    if Event.mk (stamp (r y) i) (.inr y) i.val < e then (0:ℝ) else 0) = _
  simp only [ite_self,sum_const_zero,add_zero]
  refine sum_congr rfl fun a _ => ?_
  rw [earlier,preceding,← sum_boole,mul_sum]
  simp only [mul_ite,mul_one,mul_zero]

def hopValue (m ν : ℕ) (x : Site n) (a : Arc n) (v : ℝ) :=
  if hit x a then lam m ν (v + bit (x = src a)) else 1

theorem tip_hop (m ν : ℕ) (x : Site n) (a : Arc n) (v : ℝ) :
    tipFactor m ν x (some (dst a,src a)) v = hopValue m ν x a v := by
  by_cases h : x = dst a
  · subst x
    simp [tipFactor,hopValue,hit,(src_ne_dst a).symm,bit]
  by_cases k : x = src a <;> simp [tipFactor,hopValue,hit,bit,h,k,src_ne_dst]

def hopTrail (m ν : ℕ) (x : Site n) (s : Script n d) (v : ℝ) (a : Arc n) (r : Slot d) :=
  ∏ i : Fin r.1, hopValue m ν x a (v + previous x s ⟨stamp r i,.inl a,i.val⟩)

def flight (m ν : ℕ) (x : Site n) (s : Script n d) (v : ℝ) :=
  ∏ a, hopTrail m ν x s v a (s a)

def pause (m ν : ℕ) (x : Site n) (s : Script n d) (v a : ℝ) (r : Slot d) :=
  ∏ i : Fin r.1, diagRate m ν a (v + previous x s ⟨stamp r i,.inr x,i.val⟩)

theorem pause_factor (m ν : ℕ) (u : Site n → ℝ) (x : Site n) (s : Script n d)
    (r : Rings n d) (v : ℝ) :
    ((timeList (both s r)).map (fun e =>
      valueAt m ν u x e.label (v + offset x (timeList (both s r)) e))).prod =
    flight m ν x s v * pause m ν x s v (u x) (r x) := by
  simp only [timeList_prod,offsets]
  simp only [Fintype.prod_sum_type,toEvent,both,Sum.elim_inl,
    Sum.elim_inr,valueAt,tip_hop,flight,hopTrail]
  congr 1
  rw [prod_eq_single_of_mem x (mem_univ _) (fun y _ hy => by simp [hy.symm])]
  simp only [ite_true,pause]
  rfl

def adjusted (m ν : ℕ) (x : Site n) (s : Script n d) (v : ℝ) (q : Shot n) :=
  flight m ν x s v * tipFactor m ν x q (v + delta x s)

def balanced (σ τ : State m n) (q : Shot n) (s : Script n d) :=
  ∀ x, ((σ x).val:ℝ) + delta x s + kick x q = (τ x).val

theorem layer_entry (hu : Slots u) (ν : ℕ) (σ τ : State m n) (s : Script n d)
    (r : Rings n d) (q : Shot n) :
    layer m ν u (reading (both s r)) q σ τ =
      (∏ x, adjusted m ν x s (σ x).val q * pause m ν x s (σ x).val (u x) (r x)) *
        bit (balanced σ τ q s) := by
  rw [layer_tensor hu,tensor,of_apply]
  simp only [reading,entry_value _ _ _ (timeList_strict _),entry,displacements,
    pause_factor,balanced,bit_all,adjusted,prod_mul_distrib]
  ring

end QXY.Bose
