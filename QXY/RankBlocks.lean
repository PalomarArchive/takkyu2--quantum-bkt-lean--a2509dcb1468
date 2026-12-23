module

public import QXY.RankSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A staircase bound on the entire product, obtained without a separate maximum for either endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Mark

variable {I : Type} {F : Mark.Field I} {S T : Finset I} {e t : I → ℝ} {i j : I}
    {h a b p v : ℝ} {k d D : ℕ}

def Stair (F : Mark.Field I) (S : Finset I) (k : ℕ) (p : ℝ) :=
  ∀ T ⊆ S, T.card+k = S.card → p ≤ ∏ i ∈ T, Real.sqrt (1-F.atHop i S ^ 2)

theorem Stair.step (c : Chronology F S t e) (hh : F.h ≤ h) (ha : MeanEnds F S e a)
    (hb : 0 ≤ b) (hl : k+d ≤ S.card)
    (he : b^2 ≤ 1-(a+h*((k:ℝ)+d))^2) (ht : Stair F S (k+d) p) :
    Stair F S k (b^d*p) := by
  induction d generalizing k with
  | zero => simpa using ht
  | succ d ih =>
    intro T hu hv
    have hn : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi,h₁⟩ := select_rank c hh ha hu hn
    have hx : (T.card:ℝ)+k = S.card := by exact_mod_cast hv
    have h₂ : |F.atHop i S| ≤ a+h*((k:ℝ)+↑(d+1)) := by
      apply h₁.trans
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (c.hp.le.trans hh)
      push_cast; linarith
    have h₃ : b ≤ Real.sqrt (1-F.atHop i S^2) := by
      apply Real.le_sqrt_of_sq_le
      exact he.trans (sub_le_sub_left (by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₂ _) _)
    have h₄ : Stair F S (k+1) (b^d*p) := by
      apply ih (by omega) (by push_cast at *; rw [show (k:ℝ)+1+d=k+(d+1:ℝ) by ring]; exact he)
      rwa [show k+1+d=k+d.succ by omega]
    rw [pow_succ',mul_assoc,← mul_prod_erase _ _ hi]
    exact (mul_le_mul_of_nonneg_left (h₄ _ ((erase_subset ..).trans hu)
      (by have := card_erase_add_one hi; omega)) hb).trans
        (mul_le_mul_of_nonneg_right h₃ (prod_nonneg fun _ _ => Real.sqrt_nonneg _))

def SlopeFloor (a h v : ℝ) (D k : ℕ) (p : ℝ) :=
  ∀ {I : Type} {F : Mark.Field I} {S : Finset I} {e t : I → ℝ},
    Chronology F S t e → F.h ≤ h → MeanEnds F S e a → D ≤ S.card →
    (∀ i ∈ S, v^2 ≤ 1-F.atHop i S^2) → Stair F S k (p*v^(S.card-D))

theorem floor_last (hv : 0 ≤ v) (hk : k ≤ D) :
    SlopeFloor a h v D k (1*v^(D-k)) := by
  intro I F S e t c hh ha hs he T ht ht'
  rw [one_mul,← pow_add,show D-k+(S.card-D)=T.card by omega,← prod_const]
  exact prod_le_prod₀ (fun _ _ => hv) fun i hi => Real.le_sqrt_of_sq_le (he i (ht hi))

theorem floor_step (hb : 0 ≤ b) (hl : k+d ≤ D)
    (he : b^2 ≤ 1-(a+h*((k:ℝ)+d))^2) (ht : SlopeFloor a h v D (k+d) p) :
    SlopeFloor a h v D k (b^d*p) := by
  intro I F S e t c hh he' hs hx
  rw [mul_assoc]
  exact Stair.step c hh he' hb (hl.trans hs) he (ht c hh he' hs hx)

theorem SlopeFloor.weight (g : SlopeFloor a h v D 0 p)
    (c : Chronology F S t e) (hh : F.h ≤ h) (ha : MeanEnds F S e a) (hs : D ≤ S.card)
    (hx : ∀ i ∈ S, v^2 ≤ 1-F.atHop i S^2) :
    p*v^(S.card-D) ≤ F.weight S :=
  g c hh ha hs hx _ (Subset.refl _) rfl

end QXY.Polar
