module

public import QXY.Earlier
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Permute all designated time intervals. The distinct permutations contribute a factorial to the available fraction. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray
variable {d k b : ℕ}

def fill (h : k*b = ticks d) (v : Equiv.Perm (Fin k) × (Fin k → Fin b)) : Times d k :=
  fun i => arrange h v.2 (v.1 i)

theorem lane_id (i j : Fin k) (u v : Fin b) (he : i.val*b+u.val = j.val*b+v.val) :
    i = j := by
  have ha (x y : Fin k) (r s : Fin b) (h : x.val < y.val) :
      x.val*b+r.val < y.val*b+s.val := by
    have hh := Nat.mul_le_mul_right b h
    change (x.val+1)*b ≤ _ at hh
    rw [Nat.succ_mul] at hh
    omega
  apply Fin.ext
  exact le_antisymm (le_of_not_gt (fun h => (ha j i v u h).ne he.symm))
    (le_of_not_gt (fun h => (ha i j u v h).ne he))

theorem fill_inj (h : k*b = ticks d) : Function.Injective (fill h) := by
  rintro ⟨p,u⟩ ⟨q,v⟩ he
  have hh : p = q := by
    ext i
    exact congrArg Fin.val (lane_id (p i) (q i) (u (p i)) (v (q i))
      (congrArg Fin.val (congrFun he i)))
  subst q
  have hv : u = v := by
    apply arrange_inj h
    funext i
    obtain ⟨j,rfl⟩ := p.surjective i
    exact congrFun he j
  rw [hv]

def prolong (p : Equiv.Perm (Fin k)) (l : ℕ) : Equiv.Perm (Fin (k+l)) :=
  finSumFinEquiv.symm.trans ((p.sumCongr (Equiv.refl (Fin l))).trans finSumFinEquiv)

theorem prolong_left (p : Equiv.Perm (Fin k)) (l : ℕ) (i : Fin k) :
    prolong p l (i.castAdd l) = (p i).castAdd l := by
  simp [prolong]

end QXY.Mark
