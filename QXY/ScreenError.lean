module

public import QXY.SixTails
public import QXY.BandPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One orientation can carry fourteen completely unrestricted reverse events. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray
variable {d k a j : ℕ} {s : Slot d}

variable {p : ℕ} {z : ℝ} {b : Bool}

theorem interval_choice (hz : 0 ≤ z) (hu : z < 3/7) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ ((j:ℝ)-1)/7 ≤ z ∧ z < (j:ℝ)/7 := by
  rcases lt_or_ge z (1/7) with h|h
  · exact ⟨1,by norm_num,by norm_num,by norm_num; exact hz,by simpa using h⟩
  rcases lt_or_ge z (2/7) with h'|h'
  · exact ⟨2,by norm_num,by norm_num,by push_cast; linarith,by simpa using h'⟩
  exact ⟨3,by norm_num,by norm_num,by push_cast; linarith,by simpa using hu⟩

theorem Screen.controls (h : Screen s) (hd : s.1 ≤ d) (hl : 43 ≤ s.1) (hu : s.1 ≤ 64)
    (hz : 0 ≤ z) (hp : p ≤ s.1)
    (hc : ∀ j : ℕ, z < (j:ℝ)/7 → p ≤ visits (band d j b) s.2) :
    (p:ℝ) ≤ 43 + ((s.1:ℝ)-14)*z := by
  have hx : 43 ≤ (s.1:ℝ) := by exact_mod_cast hl
  rcases lt_or_ge z (3/7) with ht|ht
  · obtain ⟨j,hj,hj',ha,hb⟩ := interval_choice hz ht
    have hv := (Nat.mul_le_mul_left 7 (hc j hb)).trans (h hd j hj hj' b)
    have he : 7*(p:ℝ) ≤ 301+((s.1-14:ℕ):ℝ)*((j-1:ℕ):ℝ) := by exact_mod_cast hv
    rw [Nat.cast_sub (by omega),Nat.cast_sub hj] at he
    push_cast at he
    linarith only [he,mul_le_mul_of_nonneg_left ha (show 0 ≤ (s.1:ℝ)-14 by linarith)]
  have hv : (s.1:ℝ) ≤ 64 := by exact_mod_cast hu
  have he : (p:ℝ) ≤ s.1 := by exact_mod_cast hp
  linarith only [hv,he,mul_le_mul_of_nonneg_left ht (show 0 ≤ (s.1:ℝ)-14 by linarith)]

theorem Screen.error {I : Type} [Fintype I] (h : Screen s) (a : I)
    (hl : 43 ≤ s.1) (hu : s.1 ≤ 64) {u : Event I} (ht : 0 ≤ u.time) (hv : u.time < 1) :
    -43+14*(1-u.time) ≤ (earlier a s u:ℝ)-s.1*u.time ∧
    (earlier a s u:ℝ)-s.1*u.time ≤ 43-14*u.time := by
  rcases le_or_gt s.1 d with hd|hd
  · have he := h.controls (b := false) hd hl hu ht (earlier_le a s u)
      (fun _ => before_band a hd (by omega))
    have ha := h.controls (p:=s.1-earlier a s u) (b := true) hd hl hu
      (sub_nonneg.mpr hv.le) (by omega) (fun _ => after_band a hd (by omega))
    rw [Nat.cast_sub (earlier_le ..)] at ha
    constructor <;> linarith
  have hx : Evenly s := by
    intro i
    have hp : 0 < s.1 := by omega
    simp only [stamp,not_le.mpr hd,ite_false,mul_div_cancel₀ _ (by positivity : (s.1:ℝ) ≠ 0)]
    exact ⟨le_rfl,by linarith⟩
  constructor <;> linarith [evenly_lo a hx hv,evenly_hi a hx ht]

end QXY.Mark
