module

public import QXY.MeterCell1
public import QXY.MeterCell2
public import QXY.MeterCell3
public import QXY.MeterCell4
public import QXY.MeterCell5
public import QXY.OrderPhase
public import QXY.PolarEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select one of five certified estimates by the mean squared endpoint magnetization. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark QXY.Ray QXY.Rough

def meterCell (z : ℝ) :=
  if z ≤ (110/1000:ℝ)^2 then Cell1.row else
  if z ≤ (148/1000:ℝ)^2 then Cell2.row else
  if z ≤ (177/1000:ℝ)^2 then Cell3.row else
  if z ≤ (206/1000:ℝ)^2 then Cell4.row else Cell5.row

theorem cell_mem {z : ℝ} (hz : 0 ≤ z) (he : z ≤ (225/1000:ℝ)^2) :
    (meterCell z).lo^2 ≤ z ∧ z ≤ (meterCell z).a^2 := by
  unfold meterCell
  split_ifs
  · exact ⟨show (0/1000:ℝ)^2 ≤ z by simpa using hz,by assumption⟩
  all_goals exact ⟨le_of_not_ge (by assumption),by assumption⟩

def Tall (m : ℕ) := 500 ≤ cap m

variable {m n : ℕ} {σ τ : State m n} {x : Site n}

def height (σ τ : State m n) (x : Site n) :=
  averageSq σ τ x / cap m^2

def rowAt (σ τ : State m n) (x : Site n) := meterCell (height σ τ x)

def InsideMeter (σ τ : State m n) (x : Site n) :=
  height σ τ x ≤ (225/1000:ℝ)^2 ∧ gauge (σ x) ≤ 41 ∧ gauge (τ x) ≤ 41

theorem InsideMeter.range (h : InsideMeter σ τ x) :
    (rowAt σ τ x).lo^2*cap m^2 ≤ averageSq σ τ x ∧
      averageSq σ τ x ≤ (rowAt σ τ x).a^2*cap m^2 := by
  have hp := cap_pos m
  have hx : 0 ≤ height σ τ x := by unfold height averageSq; positivity
  obtain ⟨hl,he⟩ := cell_mem hx h.1
  exact ⟨(le_div_iff₀ (pow_pos hp _)).mp hl,(div_le_iff₀ (pow_pos hp _)).mp he⟩

theorem InsideMeter.middle (h : InsideMeter σ τ x) :
    |(Mark.phase σ τ x).c| ≤ (rowAt σ τ x).a :=
  mid_bound h.range.2 (rowAt σ τ x).check.valid.center

theorem Tall.mesh (hm : Tall m) (σ τ : State m n) (x : Site n) :
    (Mark.phase σ τ x).h ≤ 1/1000 := by
  change 1/(2*cap m) ≤ _
  unfold Tall at hm
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem InsideMeter.box (h : InsideMeter σ τ x) (hm : Tall m) :
    (rowAt σ τ x).H.Box (Mark.phase σ τ x).weight :=
  (rowAt σ τ x).box _ (phase_ordered σ τ x) h.middle (hm.mesh σ τ x)

theorem InsideMeter.mean (h : InsideMeter σ τ x) :
    |mz (σ x)|+|mz (τ x)| ≤ 2*(rowAt σ τ x).a * cap m := by
  have hp := cap_pos m
  have ha := (rowAt σ τ x).check.valid.center
  have he := h.range.2
  unfold averageSq at he
  have hh := sq_nonneg (|mz (σ x)|-|mz (τ x)|)
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,sq_abs,sq_abs]
  rw [sub_sq,sq_abs,sq_abs] at hh
  linarith only [hh,he]

theorem InsideMeter.ends (h : InsideMeter σ τ x) {d : ℕ} {I : Type} [Fintype I]
    {s : Schedule d I} (p : I → Arc n) (hs : Separate s)
    (hx : (σ x).val + changeAt p x s = (τ x).val) :
    MeanEnds (Mark.phase σ τ x) (inc x (cloud p s)) (fun u => jump x u.2)
      (rowAt σ τ x).a := by
  have hp := cap_pos m
  have hz := show changeAt p x s = (τ x).val - ((σ x).val:ℝ) by linarith
  rw [MeanEnds,sign_change p x hs,hz,
    show (Mark.phase σ τ x).c-(Mark.phase σ τ x).h*((τ x).val-((σ x).val:ℝ)) =
      mz (σ x)/cap m by unfold Mark.phase mz; dsimp only; field_simp; ring,
    show (Mark.phase σ τ x).c+(Mark.phase σ τ x).h*((τ x).val-((σ x).val:ℝ)) =
      mz (τ x)/cap m by unfold Mark.phase mz; dsimp only; field_simp; ring,
    abs_div,abs_div,abs_of_pos hp,← add_div,div_le_iff₀ hp]
  exact h.mean

end QXY.Polar
