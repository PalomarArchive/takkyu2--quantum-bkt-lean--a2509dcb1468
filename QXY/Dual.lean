module

public import QXY.Constraint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rotated derivative on periodic heights, with a fixed integral reference current. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n r : ℕ}

abbrev Surface (n : ℕ) := Site n → ℝ

def tail (e : Bond n) := project n (left e)
def head (e : Bond n) := project n (right e)

@[simp] theorem tailH (x : Site n) : tail (x,false) = x := by simp [tail,left]
@[simp] theorem headV (x : Site n) : head (x,true) = x := by simp [head,right]
@[simp] theorem tailV (x : Site n) : tail (x,true) = x - step false := by
  rw [tail,show left (x,true) = pick x - unitH from rfl,map_sub,project_pick]
  simp [step,unitH,project]
@[simp] theorem headH (x : Site n) : head (x,false) = x - step true := by
  rw [head,show right (x,false) = pick x - unitV from rfl,map_sub,project_pick]
  simp [step,unitV,project]

theorem ends (e : Bond n) : dist e.1 (tail e) ≤ 1 ∧ dist e.1 (head e) ≤ 1 :=
  ⟨(dist_le (project_pick e.1) rfl).trans (dual_ends e).2.1,
    (dist_le (project_pick e.1) rfl).trans (dual_ends e).2.2⟩

def inner (c : Site n) (r : ℕ) (e : Bond n) :=
  dist c (tail e) ≤ r ∧ dist c (head e) ≤ r

theorem inner_of_touch {c : Site n} {e : Bond n} (h : dist c e.1 ≤ r) : inner c (r+1) e :=
  ⟨(dist_tri _ e.1 _).trans (Nat.add_le_add h (ends e).1),
    (dist_tri _ e.1 _).trans (Nat.add_le_add h (ends e).2)⟩

theorem not_inner_zero (c : Site n) (e : Bond n) : ¬inner c 0 e := by
  have eq (y : Site n) (h : dist c y ≤ 0) : c = y := by
    obtain ⟨v,hv,he⟩ := dist_lift (pick c) y
    rw [project_pick] at he
    rw [← project_pick c,sep_zero (Nat.eq_zero_of_le_zero (he.le.trans h)),hv]
  rintro ⟨h,k⟩
  have hu := (eq _ h).symm.trans (eq _ k)
  rcases e with ⟨x,i⟩
  cases i <;> simp only [tailH,headH,tailV,headV] at hu
  · exact (step_ne_zero _) (sub_eq_self.mp hu.symm)
  · exact (step_ne_zero _) (sub_eq_self.mp hu)

def lift (f : Surface n) (x : Plane) := f (project n x)

theorem periodic (f : Surface n) : Lifted n 0 (lift f) := by
  intro x v hv
  simp [lift,map_add,hv]

def rot (n : ℕ) : Surface n →ₗ[ℝ] Stream n where
  toFun f e := f (tail e) - f (head e)
  map_add' f g := by ext; simp; ring
  map_smul' u f := by ext; simp [mul_sub]

theorem rot_at (f : Surface n) (e : Bond n) :
    rot n f e = f (tail e) - f (head e) := rfl

theorem curl_lift (f : Surface n) : curl n (lift f) = rot n f := rfl

theorem rot_source (f : Surface n) (x : Site n) : source x (rot n f) = 0 :=
  source_curl (periodic f) _

def lower (n : ℕ) (f : Plane → ℝ) (x : Site n) := f (pick x)

theorem lift_lower {f : Plane → ℝ} (hf : Lifted n 0 f) : lift (lower n f) = f := by
  funext x
  simpa [lift,lower] using lifted_equal hf (project_pick (project n x))

theorem rot_lower {f : Plane → ℝ} (hf : Lifted n 0 f) : rot n (lower n f) = curl n f :=
  by rw [← curl_lift,lift_lower hf]

def via (P : Stream n) (k : ℤ) (f : Surface n) := (k:ℝ) • P + rot n f

@[simp] theorem via_zero (P : Stream n) (f : Surface n) : via P 0 f = rot n f := by simp [via]
@[simp] theorem via_one (P : Stream n) (f : Surface n) : via P 1 f = P + rot n f := by simp [via]

theorem via_sub (P : Stream n) (k : ℤ) (f g : Surface n) (u : ℝ) :
    via P k (g-u • f) = via P k g - u • rot n f := by
  rw [via,via,map_sub,map_smul,add_sub_assoc]

end QXY.Dipole
