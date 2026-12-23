module

public import QXY.Background
public import QXY.Palette
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The short layer forces a nonzero total winding with probability at least one quarter. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Ray

variable {m n d k : ℕ} (p : Settings) (E : Background m n)

def extreme (x : Site n) (z : Trial E d) := ¬ Central m (E.first z.1 x).val
def overflow (x : Site n) (z : Trial E d) := ¬ Few p.K x z.2

theorem colored_bad (hl : Large p m) (S : Finset (Site n)) (z : Trial E d) :
    (∑ B, colored p E B z * bit (S ⊆ B)) ≤ raw p E z * shock (extreme E) (overflow p E) S z := by
  have he : shock (extreme E) (overflow p E) S z =
      ∏ x ∈ S, defect p (E.first z.1) z.2 x := by
    simp only [shock,extreme,overflow,not_not,defect]
  simp only [colored,raw,mul_assoc (E.wt z.1),← mul_sum,he]
  exact mul_le_mul_of_nonneg_left
    (require_bad (E.first z.1) (E.last z.1) z.2 hl S) (E.law.nn _)

theorem layer_wind (E : Background m (sample k)) (hl : Large p m)
    (hm : 0 < ∑' z : Trial E d, raw p E z)
    (he : Light (raw (d := d) p E) (extreme E)) (ho : Light (raw (d := d) p E) (overflow p E)) :
    (∑' z : Trial E d, raw p E z) ≤
      4 * ∑' z : Trial E d, raw p E z * bit (nonzero E z) :=
  colors_wind (raw_weight p E d) (colored_weight p E d) (colored_sum p E hl) hm he ho
    (colored_bad p E hl) (nonzero E) (colored_wind p E (sample_huge k) d)

end QXY.Ray
