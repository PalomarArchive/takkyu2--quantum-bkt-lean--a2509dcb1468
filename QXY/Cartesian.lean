module

public import QXY.Sandwich
public import QXY.SheetBlock
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Real planar coordinates. Here sx is twice the spin component and
sr is the real skew difference of raising and lowering. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {m n : ℕ}

def sx (m : ℕ) (x : Site n) := raise m x + lower m x
def sr (m : ℕ) (x : Site n) := raise m x - lower m x
def planar (m : ℕ) (x : Site n) (b : Bool) := if b then sr m x else sx m x

theorem ladder_comm (m : ℕ) {x y : Site n} (h : x ≠ y) :
    lower m x * raise m y = raise m y * lower m x := by
  rw [lower_tensor,raise_tensor]
  exact slot_comm h _ _

theorem planar_edge (m : ℕ) (e : Bond n) : hop m (e,true) + hop m (e,false) =
    (1/2:ℝ) • (sx m (tip e) * sx m e.1 - sr m (tip e) * sr m e.1) := by
  change raise m e.1 * lower m (tip e) + raise m (tip e) * lower m e.1 = _
  rw [← ladder_comm m (tip_ne e)]
  simp only [sx,sr,add_mul,sub_mul,mul_add,mul_sub]
  module

abbrev pairedSpin (m n : ℕ) := Mat (Site n → Digit m × Digit m) ℂ

abbrev cartGood (M : pairedSpin m n) := Generated (siteLetter (cartesian (physical m))) M

theorem cart_trace {M : pairedSpin m n} (h : cartGood M) : RealNN M.trace :=
  Generated.trace h (TraceGood.site (F := cartesian (physical m)) (cartesian_nn m))

def sumOp (A : Op m n) := duplicated false (complexify A) + duplicated true (complexify A)
def difOp (A : Op m n) := duplicated true (complexify A) - duplicated false (complexify A)

def cartOp (m : ℕ) (x : Site n) (a b : Bool) :=
  atSlot x (cartesian (physical m) (a,b))

theorem cart_op_good (m : ℕ) (x : Site n) (a b : Bool) : cartGood (cartOp m x a b) :=
  Generated.site x (a,b)

theorem cart_mixed (m : ℕ) (x : Site n) (a b : Bool) :
    cartOp m x a b = if b then Complex.I •
      (mode a false (copySpin m x false false) (copySpin m x false true) -
       mode a true (copySpin m x true false) (copySpin m x true true)) else
      mode a false (copySpin m x false false) (copySpin m x false true) +
      mode a true (copySpin m x true false) (copySpin m x true true) := by
  cases b <;> simp [cartOp,cartesian,copy_mode]

theorem cart_xs (m : ℕ) (x : Site n) : cartOp m x false false = sumOp (sx m x) := by
  simp only [cart_mixed,mode,Bool.false_eq_true,ite_false,sumOp,sx,map_add,copySpin,
    site_spin_up,site_spin_down]
  abel

theorem cart_xd (m : ℕ) (x : Site n) : cartOp m x true true = difOp (sx m x) := by
  simp only [cart_mixed,mode,chirality,Bool.false_eq_true,ite_true,ite_false,difOp,sx,
    map_add,copySpin,site_spin_up,site_spin_down,smul_sub,smul_smul,Complex.I_mul_I,
    smul_neg,neg_smul,one_smul]
  abel

theorem cart_rs (m : ℕ) (x : Site n) :
    cartOp m x false true = Complex.I • sumOp (sr m x) := by
  simp only [cart_mixed,mode,Bool.false_eq_true,ite_true,ite_false,sumOp,sr,map_sub,copySpin,
    site_spin_up,site_spin_down]
  congr 1
  abel

theorem cart_rd (m : ℕ) (x : Site n) :
    cartOp m x true false = (-Complex.I) • difOp (sr m x) := by
  simp only [cart_mixed,mode,chirality,Bool.false_eq_true,ite_true,ite_false,difOp,sr,map_sub,
    copySpin,site_spin_up,site_spin_down,smul_sub,neg_smul]
  abel

end QXY
