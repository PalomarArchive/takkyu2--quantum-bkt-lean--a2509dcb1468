module

public import QXY.DrawBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hopping-script mass and winding tests on the joint clock grid. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Bose

open QXY.Ray

variable {m n ν d : ℕ} {u : Site n → ℝ} {w : Arc n → ℝ} {t : ℝ}

def crossAt (n : ℕ) (i : Bool) : Glyph n → ℤ := Sum.elim (cross i) (fun _ => 0)

theorem wind_merge (i : Bool) (s : Script n d) (r : Rings n d) :
    wind i (arcs (reading (both s r))) = wind i (reading s) := by
  have he (v : List (Glyph n)) : wind i (arcs v) = (v.map (crossAt n i)).sum := by
    induction v with
    | nil => rfl
    | cons a l ih =>
      cases a <;> simp [crossAt,wind] at * <;> simp [ih]
  rw [he,reading_sum,wind,reading_sum,Fintype.sum_sum_type]
  simp [crossAt,both]

def screened (ν : ℕ) (t : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ)
    (q : Shot n) (σ τ : State m n) (i : Bool) (F : ℤ → Prop) :=
  readTest ν t u w q σ τ (fun v => F (wind i v))

theorem screen_mass (ht : 0 ≤ t) (hu : Environment u w)
    (ν : ℕ) (q : Shot n) (σ τ : State m n) (i : Bool) (F : ℤ → Prop) (d : ℕ) :
    HasSum (fun s : Script n d => seen ν t u w q σ τ s * bit (F (wind i (reading s))))
      (output t (screened ν t u w q σ τ i F) d) := by
  have hh := (draw_envelope hu ν t q σ τ (fun v => F (wind i v))).weight ht d
  have hs := (merge n d).hasSum_iff.mpr hh.sum.hasSum
  apply hs.prod_fiberwise
  intro s
  refine ((marginal_draw ht hu ν q σ τ s).mul_right _).congr_fun fun r => ?_
  simp only [Function.comp_apply,show merge n d (s,r) = both s r from rfl,readTest,wind_merge,mul_assoc]

theorem seen_weight (ht : 0 ≤ t) (hu : Environment u w) (ν : ℕ) (q : Shot n)
    (σ τ : State m n) (d : ℕ) : Weight (seen (d:=d) ν t u w q σ τ) := by
  have he := (screen_mass ht hu ν q σ τ false (fun _ => True) d).summable
  simp only [bit_true trivial,mul_one] at he
  exact ⟨seen_nn ht hu ν q σ τ,he⟩

def uniformCap (m ν : ℕ) (t : ℝ) (u : Site n → ℝ) (w : Arc n → ℝ) (q : Shot n) :=
  reserveMass t (maxStart m ν t u w q) (maxLetter m ν u w) (Glyph n)

theorem seen_bound (ht : 0 ≤ t) (hu : Environment u w) (ν : ℕ) (q : Shot n)
    (σ τ : State m n) (d : ℕ) :
    ∑' s : Script n d, seen ν t u w q σ τ s ≤ uniformCap m ν t u w q := by
  have he := (screen_mass ht hu ν q σ τ false (fun _ => True) d).tsum_eq
  simp only [bit_true trivial,mul_one] at he
  rw [he]
  exact (draw_envelope hu ν t q σ τ _).bound ht d

theorem output_nn (ht : 0 ≤ t) (hu : Environment u w)
    (ν : ℕ) (q : Shot n) (σ τ : State m n) (i : Bool) (F : ℤ → Prop) (d : ℕ) :
    0 ≤ output t (screened ν t u w q σ τ i F) d :=
  tsum_nonneg ((draw_envelope hu ν t q σ τ _).weight ht d).nn

end QXY.Bose
