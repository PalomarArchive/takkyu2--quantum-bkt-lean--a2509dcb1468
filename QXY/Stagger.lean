module

public import QXY.FillLanes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stagger only the excess events, retaining the whole phase space for the first 42. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray

variable {d k b : ℕ} {s : Slot d}

def Lined (s : Slot d) :=
  ∃ p : Equiv.Perm (Fin s.1), ∀ i : Fin s.1, i.val < s.1-42 →
    (i.val:ℝ) ≤ ((s.1-42:ℕ):ℝ) * stamp s (p i) ∧
      ((s.1-42:ℕ):ℝ) * stamp s (p i) < (i.val:ℝ)+1

def Loose (s : Slot d) := Evenly s ∨ Lined s

theorem loose_small (h : s.1 ≤ 42) : Loose s :=
  .inr ⟨Equiv.refl _,fun i hi => by omega⟩

def room (d k : ℕ) := uniform (Times d k) (fun v => bit (Loose (d := d) ⟨k,v⟩))

theorem room_full (h : ∀ v : Times d k, Loose (d := d) ⟨k,v⟩) :
    room d k = 1 :=
  ((uniform (Times d k)).congr (f := fun v => bit (Loose (d := d) ⟨k,v⟩))
    (g := fun _ => 1) fun v => bit_true (h v)).trans (Mean.const _ _)

theorem room_small (d : ℕ) (h : k ≤ 42) : room d k = 1 :=
  room_full fun _ => loose_small h

theorem room_dense (h : d < k) : room d k = 1 := by
  apply room_full
  intro v
  left
  intro i
  have hk := Nat.zero_lt_of_lt h
  change (i.val:ℝ) ≤ k * stamp (d := d) ⟨k,v⟩ i ∧
    (k:ℝ)*stamp (d := d) ⟨k,v⟩ i < (i.val:ℝ)+1
  simp only [stamp,not_le.mpr h,ite_false,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  exact ⟨le_rfl,by linarith⟩

def block (h : k*b = ticks d) (u : (Equiv.Perm (Fin k) × (Fin k → Fin b)) × Times d 42) :=
  Fin.append (fill h u.1) u.2

theorem block_inj (h : k*b = ticks d) : Function.Injective (block h) := by
  intro u v he
  have he' := (Fin.appendEquiv (α := Fin (ticks d)) k 42).injective
    (a₁ := (fill h u.1,u.2)) (a₂ := (fill h v.1,v.2)) he
  have h₂ := congrArg Prod.snd he'
  exact Prod.ext (fill_inj h (congrArg Prod.fst he')) h₂

theorem block_loose (hk : 0 < k) (hd : k+42 ≤ d) (hb : 0 < b) (h : k*b = ticks d)
    (u : (Equiv.Perm (Fin k) × (Fin k → Fin b)) × Times d 42) : Loose (d := d) ⟨k+42,block h u⟩ := by
  right
  refine ⟨prolong u.1.1.symm 42,?_⟩
  intro i hi
  change i.val < k + 42 - 42 at hi
  let j : Fin k := ⟨i.val, by omega⟩
  have he : i = j.castAdd 42 := rfl
  rw [he,prolong_left]
  have hv := arrange_even hk (by omega) hb h u.1.2 j
  simpa only [stamp,show k ≤ d by omega,hd,ite_true,Nat.add_sub_cancel,
    block,Fin.append_left,fill,Equiv.apply_symm_apply,Fin.val_castAdd] using hv

theorem room_count (d k : ℕ) :
    room d k = ((univ.filter (fun v : Times d k =>
      Loose (d := d) ⟨k,v⟩)).card : ℝ) / (ticks d:ℝ)^k := by
  change (∑ v : Times d k, bit (Loose (d := d) ⟨k,v⟩)) /
    (Fintype.card (Times d k):ℝ) = _
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  unfold bit
  rw [sum_boole]

theorem room_bound (d : ℕ) (hk : 0 < k) : (k.factorial:ℝ) / (k:ℝ)^k ≤ room d (k+42) := by
  rcases le_or_gt (k+42) d with hd|hd
  · let b := ticks d / k
    have he : k*b = ticks d := Nat.mul_div_cancel' (Nat.dvd_factorial hk (by omega))
    have hb : 0 < b := Nat.div_pos ((show k ≤ d by omega).trans (Nat.self_le_factorial d)) hk
    let s := univ.filter (fun v : Times d (k+42) => Loose (d := d) ⟨k+42,v⟩)
    have hs : univ.image (block he) ⊆ s := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _,block_loose hk hd hb he u⟩
    have hg := card_le_card hs
    rw [card_image_of_injective _ (block_inj he),card_univ,Fintype.card_prod,
      Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin] at hg
    have ht := NeZero.pos (ticks d)
    have hcast : (ticks d:ℝ)^k = (k:ℝ)^k*b^k := by
      rw [← mul_pow]
      exact_mod_cast congrArg (· ^k) he.symm
    rw [room_count,le_div_iff₀ (by positivity),pow_add,hcast,← mul_assoc,
      ← mul_assoc,div_mul_cancel₀ _ (by positivity : (k:ℝ)^k ≠ 0)]
    exact_mod_cast hg
  rw [room_dense hd]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.factorial_le_pow k)

end QXY.Mark
