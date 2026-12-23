module

public import QXY.FilmBounds
public import QXY.FilmWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer comparison at both ends of each of the 128 interpolation intervals. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
variable {A B : List Dot} {o : Dot} {f g : Dot → ℝ}

open Window

def totals (A : List Dot) (f : Dot → ℕ) (k : ℕ) :=
  addBoxes (fun o => (exactNum (f o)).times (o.lightBox k)) A

theorem totals_ok (A : List Dot) (f : Dot → ℕ) (k : ℕ) :
    (totals A f k).Holds (canvas A (fun o => read (f o)) (k/16)) :=
  collect_holds A fun o => (exactNum_holds _).times (o.lightBox_holds k)

theorem compare_three {B C D : Window} (hb : B.Holds x) (hc : C.Holds y) (hd : D.Holds z)
    (he : 401*(B.hi+C.hi) ≤ 798*D.lo) : 401*(x+y) ≤ 798*z := by
  have h : 401*((B.hi:ℝ)+C.hi) ≤ 798*D.lo := by exact_mod_cast he
  have hg := div_le_div_of_nonneg_right h unit_pos.le
  rw [mul_div_assoc,add_div,mul_div_assoc] at hg
  have h₁ := hb.2
  have h₂ := hc.2
  have h₃ := hd.1
  unfold read at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,hg]

namespace Tilt
variable (T : Tilt)

def rising (A : List Dot) (k : ℕ) := (totals A T.red k).hi
def falling (A : List Dot) (k : ℕ) := (totals A T.blue k).hi
def refund (A : List Dot) (k : ℕ) := (totals A T.blue k).lo

def test (A : List Dot) (j : ℕ) : Bool :=
  let k := 2*j
  401*(T.rising A k + T.falling A (k+2)) ≤ 798*T.refund A (k+1) &&
  401*(T.rising A (k+2) + T.falling A k) ≤ 798*T.refund A (k+1)

def center (j : ℕ) : ℝ := (↑(2*j+1:ℕ))/16

theorem passed (ht : T.test A j = true) : Pass A T.plus T.minus (center j) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hx : center j - 1/16 = ↑(2*j:ℕ)/16 := by unfold center; push_cast; ring
  have hy : center j + 1/16 = ↑(2*j+2:ℕ)/16 := by unfold center; push_cast; ring
  rw [Pass,hx,hy]
  exact ⟨compare_three (totals_ok A T.red _) (totals_ok A T.blue _)
    (totals_ok A T.blue (2*j+1)) ht.1,compare_three (totals_ok A T.red _)
      (totals_ok A T.blue _) (totals_ok A T.blue (2*j+1)) ht.2⟩

end Tilt

end QXY.Mosaic
