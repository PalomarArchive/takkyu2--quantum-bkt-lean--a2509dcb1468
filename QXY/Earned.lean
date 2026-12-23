module

public import QXY.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The energy-compensated translation bound for an arbitrary initial set of blocked sites. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n j k : ℕ} {Z : Zone n} {P : Stream n} {B : ℝ} {s : Roads n j}
  {K : Mask n} {X : Finset (Site n)} {h : Surface n}

def roomFor (n j k : ℕ) := ∀ i, j ≤ i → i < j+k → huge n i

theorem earn_reserve (T : Trial Z.P Z.budget) (k : ℕ) (hr : roomFor n j k)
    (hs : Respects K s) (hk : Closed K (Z.P + rot n h))
    (hc : Controlled j T.v (Z.P + rot n h)) (X : Finset (Site n)) :
    Succeed Z (Box Z.P K j X)
      (reserve T.weight Z.budget k j X - Ray.energy (Z.P + rot n h)/Z.budget) := by
  induction k generalizing j K h X with
  | zero =>
    rw [reserve]
    by_cases hx : X = ∅
    · subst X
      rw [bit_true rfl]
      by_cases he : Ray.energy (Z.P + rot n h) ≤ Z.budget
      · exact (finale Z hk he j).mono (sub_le_self _ (div_nonneg (energy_nn _) T.pos.le))
      exact Succeed.discard _ _ (sub_nonpos.mpr ((one_le_div T.pos).mpr (le_of_not_ge he)))
    rw [bit_false hx]
    exact Succeed.discard _ _ (sub_nonpos.mpr (div_nonneg (energy_nn _) T.pos.le))
  | succ k ih =>
    rw [reserve]
    have hh := hr j le_rfl (by omega)
    let v := Z.P + rot n h
    let R := reserve T.weight Z.budget k (j+1)
    by_cases ht : charge T.weight j X < Z.budget
    · let D := (Ray.energy v + charge T.weight j X)/Z.budget
      have hn : Next Z K j X (fun Y => R Y - D) := by
        intro A ha F _
        have hu : A ⊆ X := fun _ hy => lead_member (ha hy)
        have hv := T.solenoidal h ht hu
        have hw : Spread j A := fun _ hy _ hz => spread j X _ (ha hy) _ (ha hz)
        have h₁ := trim_closed hs hh hw hv hk
        have h₂ := controlled_next hc s hh hw hv
        have h₃ := trim_energy T.w_nn T.w_le hc s hh hw hu hv
        have he : trim v s A = Z.P + rot n (h - adjust v s A) := by
          rw [trim,map_sub,← add_sub_assoc]
        rw [show Z.P + rot n h = v from rfl,he] at h₁ h₂
        refine (ih (j:=j+1) (fun i hi hl => hr i (by omega) (by omega))
          (respects_next hs hh hw) h₁ h₂ (remain j X F)).mono ?_
        refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ T.pos.le) _
        rw [← he]
        exact h₃
      have hnr := release_all hs hn
      rw [(nextMask j X).sub R (fun _ => D),(nextMask j X).const] at hnr
      unfold D v R at hnr
      rw [add_div,add_comm (Ray.energy _/_),← sub_sub] at hnr
      exact hnr
    have hR : nextMask j X R ≤ 1 :=
      ((nextMask j X).mono (g:=fun _ => 1) (fun Y => reserve_le T.w_nn T.pos _ _ Y)).trans_eq
        ((nextMask j X).const 1)
    exact Succeed.discard _ _ (sub_nonpos.mpr
      ((sub_nonpos.mpr (hR.trans ((one_le_div T.pos).mpr (le_of_not_gt ht)))).trans
        (div_nonneg (energy_nn _) T.pos.le)))

def gain (T : Trial P B) (k : ℕ) (X : Finset (Site n)) :=
  max 0 (roll (univ : Finset (Site n)).toList (fun F => reserve T.weight B k 0 (X ∪ F)) - 1/8)

theorem gain_range (T : Trial P B) (k : ℕ) (X : Finset (Site n)) :
    gain T k X ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨le_max_left ..,max_le zero_le_one ?_⟩
  have he := (roll (univ : Finset (Site n)).toList).mono
    (f:=fun F => reserve T.weight B k 0 (X ∪ F)) (g:=fun _ => 1)
    (fun F => reserve_le T.w_nn T.pos _ _ _)
  rw [Mean.const] at he
  linarith

def Free (P : Stream n) (X : Finset (Site n)) (a : Stream n → ℝ) :=
  ∀ k f, (∀ x, ∃ l : ℤ, f x = (l:ℝ)) → (∀ c ∈ X, Blank (via P k f) c 2) →
    Period a (via P k f)

theorem release (T : Trial Z.P Z.budget) (hr : roomFor n 0 k) {a : Stream n → ℝ}
    (ha : Density Z.M.w a) (hx : Free Z.P X a) :
    gain T k X * reward Z.budget * count Z.M.w Z.W a 0 ≤ score Z.M.w Z.W a := by
  let E := roll (univ : Finset (Site n)).toList
  have ht : ∀ Y, Succeed Z (pegs Z.P Y 2) (reserve T.weight Z.budget k 0 Y - 1/8) := by
    intro Y
    have hm := earn_reserve T k hr (s:=streets n) (K:=fun _ => False)
      (fun _ _ _ h => h.elim) (fun _ h => h.elim) (controlled_start T.v) Y
    exact (hm.mono (sub_le_sub_left T.low _)).weaken
      (fun _ _ h c hc => (h.2 c hc).shrink (by decide))
  have he := sweep (univ : Finset (Site n)).toList (nodup_toList _) X _ ht
  rw [Mean.sub _ _ (fun _ => 1/8),Mean.const] at he
  obtain ⟨d,hd,he⟩ := he
  rw [gain]
  rcases le_total 0 (E (fun F => reserve T.weight Z.budget k 0 (X ∪ F)) - 1/8) with h|h
  · rw [max_eq_right h]
    exact he a ha fun l f _ hf =>
      hx l f (fun x => (hf.2 x (by simp)).2) (fun c hc => (hf.1 c hc).1)
  rw [max_eq_left h,zero_mul,zero_mul]
  exact score_nn Z.M.pos ha Z.W

end QXY.Dipole
