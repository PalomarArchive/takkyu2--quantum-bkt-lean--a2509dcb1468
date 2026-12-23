module

public import QXY.InteriorTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inject both families of straight line segments into the inner and radial edges. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

variable {m r h i j k N : ℕ} {a b c t z : ℝ} {f g : ℕ → ℝ}

abbrev Lane := Bool × ℕ × ℕ

def lanes (N : ℕ) : Finset Lane := univ ×ˢ range N ×ˢ range (N+1)

def move (m : ℕ) (p : Lane) : Edge :=
  let a := slot m (p.2.1+1)
  let b := slot m p.2.2
  let b' := slot m (p.2.2+1)
  if p.1 then ((a,b),(a,b')) else ((b,a),(b',a))

def orderMove (e : Edge) := if arrow e.1 e.2 then e else e.swap

theorem move_forward (m : ℕ) (p : Lane) : stepTo (move m p).1 (move m p).2 := by
  rcases p with ⟨_|_,i,j⟩ <;> simp [move,slot,stepTo] <;> omega

theorem move_inj (m : ℕ) : Function.Injective (move m) := by
  rintro ⟨_|_,i,j⟩ ⟨_|_,k,l⟩ he <;> simp [move,slot] at he ⊢ <;> omega

theorem move_not_swap {p q : Lane} : move m p ≠ (move m q).swap := by
  intro he
  have h₁ := move_forward m p
  rw [he] at h₁
  have h₂ := move_forward m q
  simp only [stepTo,Prod.fst_swap,Prod.snd_swap] at h₁ h₂
  omega

theorem order_inj (m : ℕ) : Function.Injective (orderMove ∘ move m) := by
  intro p q he
  simp only [Function.comp_apply,orderMove] at he
  split_ifs at he
  · exact move_inj m he
  · exact (move_not_swap he).elim
  · exact (move_not_swap he.symm).elim
  exact move_inj m (Prod.swap_injective he)

theorem move_shape (hm : N+1 = 2*m) {p : Lane} (hp : p ∈ lanes N) :
    lev (move m p).1 ≤ m ∧ lev (move m p).2 ≤ m ∧
      (lev (move m p).1 < m ∨ lev (move m p).2 < m) := by
  rcases p with ⟨_|_,i,j⟩ <;> simp [lanes] at hp <;>
    simp [move,lev_eq,slot] <;> omega

theorem move_at (hm : N+1 = 2*m) {p : Lane} (hp : p ∈ lanes N) :
    orderMove (move m p) ∈ edges (m-1) ∪ radial m := by
  have hs := move_shape hm hp
  have hn : neighbor (move m p).1 (move m p).2 := .inl (move_forward ..)
  have hw : arrow (orderMove (move m p)).1 (orderMove (move m p)).2 := by
    unfold orderMove
    split
    · assumption
    next he => exact hn.orient.resolve_left he
  have he : lev (orderMove (move m p)).1 ≤ m ∧
      (lev (orderMove (move m p)).1 < m ∨ lev (orderMove (move m p)).2 < m) := by
    unfold orderMove
    split
    · exact ⟨hs.1,hs.2.2⟩
    exact ⟨hs.2.1,hs.2.2.symm⟩
  rw [mem_union,in_edges,in_radial]
  rcases he.1.eq_or_lt with h|h
  · exact .inr ⟨hw.1,h,he.2.resolve_left (by omega)⟩
  exact .inl ⟨hw,by omega⟩

end QXY.Rings
