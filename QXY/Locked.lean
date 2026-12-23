module

public import QXY.PatchGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integral pins and vanishing currents on dual disks. A unit-source insertion is allowed. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n r d : ℕ} {P : Stream n} {f g : Surface n} {k : ℤ} {c : Site n}

def Blank (v : Stream n) (c : Site n) (r : ℕ) :=
  ∀ e, inner c r e → v e = 0

theorem Blank.point (v : Stream n) (c : Site n) : Blank v c 0 :=
  fun e h => (not_inner_zero c e h).elim

theorem Blank.part {v : Stream n} {y : Site n} (h : Blank v c d)
    (hd : dist c y + r ≤ d) : Blank v y r :=
  fun e he => h e ⟨(dist_tri c y _).trans ((Nat.add_le_add_left he.1 _).trans hd),
    (dist_tri c y _).trans ((Nat.add_le_add_left he.2 _).trans hd)⟩

theorem Blank.sub (h : Blank (via P k g) c d) (hf : Blank (rot n f) c d) (u : ℝ) :
    Blank (via P k (g-u • f)) c d := by
  intro e he
  rw [via_sub,Pi.sub_apply,Pi.smul_apply,h e he,hf e he,smul_zero,sub_zero]

def Peg (P : Stream n) (k : ℤ) (f : Surface n) (c : Site n) (d : ℕ) :=
  Blank (via P k f) c d ∧ ∃ a : ℤ, f c = a

theorem Peg.shrink (h : Peg P k f c d) (hd : r ≤ d) : Peg P k f c r :=
  ⟨h.1.part (by simpa), h.2⟩

theorem Peg.integers (h : Peg P k f c d) (hp : IntegerFlow P) {y : Site n}
    (hd : dist c y ≤ d) : ∃ a : ℤ, f y = a := by
  refine propagate (fun z => ∃ a : ℤ, f z = a) h.2 (fun e he => ?_) hd
  obtain ⟨b,hb⟩ := hp e
  have hg := h.1 e he
  rw [via,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hb,rot_at] at hg
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t+k*b,by push_cast; linarith⟩
  rintro ⟨t,ht⟩
  exact ⟨t-k*b,by push_cast; linarith⟩

theorem Peg.covers (h : Peg P k f c d) (hp : IntegerFlow P) {y : Site n}
    (hd : dist c y + r ≤ d) : Peg P k f y r :=
  ⟨h.1.part hd,h.integers hp (by omega)⟩

theorem Peg.sub (h : Peg P k g c d) (hf : Blank (rot n f) c d) (he : f c = 0) (u : ℝ) :
    Peg P k (g-u • f) c d := by
  obtain ⟨a,ha⟩ := h.2
  exact ⟨h.1.sub hf _,a,by simp [he,ha]⟩

theorem blank_constant {b : ℝ} (h : ∀ x, dist c x ≤ d → f x = b) : Blank (rot n f) c d :=
  fun e he => by rw [rot_at,h _ he.1,h _ he.2,sub_self]

theorem far_blank {φ : Plane → ℝ} {b : ℕ} (h : Pulse c r b φ) {y : Site n}
    (hd : b+d ≤ dist c y) : Blank (rot n (lower n φ)) y d ∧ lower n φ y = 0 := by
  have he (z : Site n) (hz : dist y z ≤ d) : lower n φ z = 0 := by
    refine h.far _ ?_
    rw [project_pick]
    have hh := dist_tri c z y
    rw [dist_symm z y] at hh
    omega
  exact ⟨blank_constant he,he _ (by simp)⟩

theorem blank_disjoint {v : Stream n} {φ : Plane → ℝ} {b : ℕ} (h : Pulse c r b φ)
    (hv : Blank v c (b+1)) (e : Bond n) : v e = 0 ∨ curl n φ e = 0 := by
  by_cases he : curl n φ e = 0
  · exact .inr he
  exact .inl (hv e (inner_of_touch (h.touch he)))

end QXY.Dipole
