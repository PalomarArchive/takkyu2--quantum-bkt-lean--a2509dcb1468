module

public import QXY.FourPoint
public import QXY.LieRotate
import Mathlib.Tactic.Linarith

/-! Diagonal local observables in the physical basis. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

variable {m n : ℕ}

def szval (x : Site n) (σ : State m n) : ℝ := 2 * (σ x).val - ((m:ℝ)+1)
def sz (m : ℕ) (x : Site n) : Op m n := diagonal (szval x)

theorem complexify_diagonal {D : Type} [Fintype D] [DecidableEq D] (f : D → ℝ) :
    complexify (diagonal f) = diagonal (fun i => (f i:ℂ)) := by
  ext i j
  by_cases e : i = j <;> simp [complexify_apply,e]

theorem complexify_inj {D : Type} [Fintype D] [DecidableEq D] :
    Function.Injective (complexify (D := D)) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M : Mat D ℂ => M i j) h)

theorem sz_complex (m : ℕ) (x : Site n) :
    complexify (sz m x) = atSlot x (spinOp m .z) := by
  rw [sz,complexify_diagonal,spinOp,slot_diagonal]
  simp [szval]

theorem sx_complex (m : ℕ) (x : Site n) :
    complexify (sx m x) = atSlot x (spinOp m .up + spinOp m .down) := by
  rw [sx,map_add,← site_spin_up,← site_spin_down,map_add]
  rfl

theorem sr_complex (m : ℕ) (x : Site n) :
    complexify (sr m x) = atSlot x (spinOp m .up - spinOp m .down) := by
  rw [sr,map_sub,← site_spin_up,← site_spin_down,map_sub]
  rfl

def upDown (m : ℕ) (i : Digit m) : ℝ := (i.val:ℝ) * (m + 2 - i.val)
def downUp (m : ℕ) (i : Digit m) : ℝ := (i.val+1:ℝ) * (m + 1 - i.val)

theorem pm_diagonal (m : ℕ) (x : Site n) :
    raise m x * lower m x = diagonal (fun σ => upDown m (σ x)) := by
  apply complexify_inj
  rw [map_mul,← site_spin_up,← site_spin_down,siteSpin,siteSpin,← map_mul,complexify_diagonal]
  change atSlot x (ladderC m * (ladderC m)ᵀ) = _
  rw [ladderC_pm,slot_diagonal]
  simp [upDown]

theorem mp_diagonal (m : ℕ) (x : Site n) :
    lower m x * raise m x = diagonal (fun σ => downUp m (σ x)) := by
  apply complexify_inj
  rw [map_mul,← site_spin_up,← site_spin_down,siteSpin,siteSpin,← map_mul,complexify_diagonal]
  change atSlot x ((ladderC m)ᵀ * ladderC m) = _
  rw [ladderC_mp,slot_diagonal]
  simp [downUp]

def transverseSq (m : ℕ) (i : Digit m) := 2 * (upDown m i + downUp m i)

theorem transverse_eq (m : ℕ) (x : Site n) :
    sx m x * sx m x - sr m x * sr m x = diagonal (fun σ => transverseSq m (σ x)) := by
  have he : sx m x * sx m x - sr m x * sr m x =
      (2:ℝ) • (raise m x * lower m x + lower m x * raise m x) := by
    simp only [sx,sr,add_mul,mul_add,sub_mul,mul_sub,two_smul]
    abel
  rw [he,pm_diagonal,mp_diagonal]
  ext σ τ
  by_cases e : σ = τ <;> simp [e,transverseSq]

theorem transverse_le (m : ℕ) (i : Digit m) : transverseSq m i ≤ 4 * cap m^2 := by
  unfold transverseSq upDown downUp cap spin
  nlinarith [sq_nonneg ((i.val:ℝ) - (m:ℝ)/2),sq_nonneg ((i.val:ℝ) - (m:ℝ)/2 - 1)]

end QXY
