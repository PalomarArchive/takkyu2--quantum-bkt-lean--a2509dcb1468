module

public import QXY.MixedBond

/-! Trace-positive bond expansions for the double cover, with and without a common twist. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace

namespace QXY

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]

def copySpin (m : ℕ) (x : X) (b j : Bool) := duplicated j (siteSpin m x b)

theorem copy_mode (m : ℕ) (x : X) (b a : Bool) :
    mode a b (copySpin m x b false) (copySpin m x b true) =
      atSlot x (mixed (physical m) (a,b)) := by
  cases a <;> simp [mode,copySpin,siteSpin,dup_slot,mixed,physical,replicated]

abbrev BlockIndex (E : Type) := (E × Bool) × Bool

def sheetBlock (m : ℕ) (g : Net E X) (s : E → Bool) (p : BlockIndex E) :=
  (1/2:ℂ) • (atSlot (g p.1.1 true) (mixed (physical m) (p.2,p.1.2)) *
    atSlot (g p.1.1 false) (mixed (physical m) (switchSheet (s p.1.1) p.2,!p.1.2)))

omit [Fintype E] in
theorem block_good (m : ℕ) (g : Net E X) (s : E → Bool) : TraceGood (sheetBlock m g s) := by
  have h : TraceGood (mixed (physical m)) := mixed_nn m
  apply good_generated (h.site (X := X))
  intro p
  exact Generated.smul ⟨1/2,by norm_num,by norm_num⟩
    ((Generated.site _ _).mul (Generated.site _ _))

def signs (s : E → Bool) (p : BlockIndex E) := reflectSign (s p.1.1) p.2
def rotations (s : E → Bool) (p : BlockIndex E) := rotateSign (s p.1.1) p.2
def oppTags (s : E → Bool) : Tags (E × Bool) := fun p => opposite (s p.1.1) p.2 p.1.2

theorem sheet_reflect (m : ℕ) (c : ℝ) (g : Net E X) (s : E → Bool) (u : Tags E) :
    install c (sheetBlock m g (plainSheets E)) (fun p => signs s p * u p.1) =
      twoSheet m c g s (common u) := by
  simp only [install,twoSheet,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun e _ => sum_congr rfl fun b _ => ?_
  have he := congrArg ((u (e,b)) • ·) (mode_reflect (s e) b
    (copySpin m (g e true) b) (copySpin m (g e false) (!b)))
  simp only [Finset.smul_sum, copy_mode,smul_smul] at he
  simp only [sheetBlock,plainSheets,signs,smul_smul]
  simp only [switchSheet, Bool.false_eq_true,ite_false] at *
  simp only [common,crossedTerm,copySpin,switchSheet] at *
  simpa only [mul_comm (u (e,b)),mul_assoc] using he

theorem sheet_rotate (m : ℕ) (c : ℝ) (g : Net E X) (s : E → Bool) :
    install c (sheetBlock m g s) (rotations s) =
      twoSheet m c g (plainSheets E) (oppTags s) := by
  simp only [install,twoSheet,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun e _ => sum_congr rfl fun b _ => ?_
  have he := mode_rotate (s e) b (copySpin m (g e true) b) (copySpin m (g e false) (!b))
  simp only [copy_mode] at he
  exact he

theorem sheet_switch (m : ℕ) (c : ℝ) (g : Net E X) (s : E → Bool) :
    install c (sheetBlock m g s) (fun _ => 1) =
      twoSheet m c g s (oppTags s) := by
  simp only [install,twoSheet,Fintype.sum_prod_type,one_smul]
  congr 1
  refine sum_congr rfl fun e _ => sum_congr rfl fun b _ => ?_
  have he := mode_switch (s e) b (copySpin m (g e true) b) (copySpin m (g e false) (!b))
  simp only [copy_mode] at he
  exact he

theorem sheet_plain (m : ℕ) (c : ℝ) (g : Net E X) (u : Tags E) :
    install c (sheetBlock m g (plainSheets E)) (fun p => u p.1) =
      twoSheet m c g (plainSheets E) (common u) := by
  simpa only [plainSheets,signs,reflectSign,Bool.false_eq_true,false_and,ite_false,one_mul]
    using sheet_reflect m c g (plainSheets E) u

end QXY
