module

public import QXY.NextDisk
public import QXY.Primitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cutting out a disk of current while preserving all previously frozen edges. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Dipole

open QXY.Ray

variable {n j : ℕ} {v : Stream n} {s : Roads n j} {K : Mask n} {c : Site n}
  {A : Finset (Site n)} {e : Bond n} {B : ℝ}

theorem plateau_range (s : Roads n j) (c x : Site n) :
    plateau s c x ∈ Set.Icc (0:ℝ) 1 := by
  have hr : 0 < (radius j:ℝ) := by exact_mod_cast radius_pos j
  unfold plateau lower wave
  exact ⟨by positivity,(div_le_one hr).mpr (by exact_mod_cast (min_le_left ..))⟩

theorem plateau_lip (s : Roads n j) (c : Site n) (e : Bond n) :
    |rot n (plateau s c) e| ≤ 1/(radius j:ℝ) := by
  rw [plateau,rot_lower (wave_lifted s c),curl_at]
  exact wave_step s c _ _ (dual_ends e).1

theorem plateau_zero (s : Roads n j) (h : 17*radius j ≤ dist c e.1 - 1) :
    plateau s c (tail e) = 0 ∧ plateau s c (head e) = 0 := by
  have h₀ := radius_pos j
  have hw (y : Site n) (hy : dist e.1 y ≤ 1) : plateau s c y = 0 := by
    have := dist_tri c y e.1
    rw [dist_symm y e.1] at this
    exact wave_zero s c (by rw [project_pick]; omega)
  exact ⟨hw _ (ends e).1,hw _ (ends e).2⟩

def patch (v : Stream n) (s : Roads n j) (c : Site n) : Surface n :=
  plateau s c * chart v c (24*radius j)

theorem patch_far (v : Stream n) (s : Roads n j) (h : 17*radius j < dist c e.1) :
    rot n (patch v s c) e = 0 := by
  obtain ⟨ht,hh⟩ := plateau_zero s (c:=c) (e:=e) (by omega)
  simp only [rot_at,patch,Pi.mul_apply,ht,hh,zero_mul,sub_zero]

theorem patch_near (s : Roads n j) (hh : huge n j) (hv : Solenoidal v c (24*radius j))
    (he : dist c e.1 ≤ 17*radius j) :
    rot n (patch v s c) e = plateau s c (tail e) * v e +
      rot n (plateau s c) e * chart v c (24*radius j) (head e) := by
  have := radius_pos j
  have hu := margin j
  unfold huge at hh
  have he' := chart_rot hv (by omega) (e:=e) (by omega)
  rw [patch,← he']
  simp only [rot_at,Pi.mul_apply]
  ring

theorem patch_preserves (hs : Respects K s) (hh : huge n j)
    (hv : Solenoidal v c (24*radius j)) (hk : Closed K v) : Closed K (rot n (patch v s c)) := by
  intro e he
  by_cases h : dist c e.1 ≤ 17*radius j
  · have h₀ : Flat s (lift (plateau s c)) := by
      rw [plateau,lift_lower (wave_lifted s c)]
      exact wave_flat s c
    rw [patch_near s hh hv h,hk e he,hs _ h₀ e he,mul_zero,zero_mul,add_zero]
  exact patch_far v s (lt_of_not_ge h)

theorem patch_le (s : Roads n j) (hh : huge n j) (hv : Solenoidal v c (24*radius j))
    (he : dist c e.1 ≤ 17*radius j)
    (hm : ∀ b : Bond n, dist c b.1 ≤ 24*radius j → |v b| ≤ B) (hb : 0 ≤ B) :
    |v e - rot n (patch v s c) e| ≤ 64*B := by
  have hr : 0 < (radius j:ℝ) := by exact_mod_cast radius_pos j
  have ht := plateau_range s c (tail e)
  have hh' := hm e (by omega)
  have hp : |plateau s c (tail e) * v e| ≤ B := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hh' (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hu := mul_le_mul (plateau_lip s c e) (chart_le hm hb (head e)) (abs_nonneg _) (by positivity)
  rw [← abs_mul,Nat.cast_mul,Nat.cast_ofNat,show 1/(radius j:ℝ)*(2*(24*radius j)*B) = 48*B by
    field_simp; ring] at hu
  rw [patch_near s hh hv he]
  exact (abs_sub ..).trans ((add_le_add hh' ((abs_add_le ..).trans
    (add_le_add hp hu))).trans (by linarith))

end QXY.Dipole
