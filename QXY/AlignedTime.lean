module

public import QXY.FilmInfinite
public import QXY.StaggerError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For very large counts use all permutations of uniform ordered placements. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mosaic

open QXY.Ray QXY.Pulse Real

variable {a b c d k l n i j r s : ℕ} {x y z t h u v q : ℝ}
open QXY.Mark
variable {I : Type} [Fintype I] {p l₀ b₀ : ℕ} {w : Slot d} {u₀ : Event I}

def Aligned (w : Slot d) :=
  ∃ e : Equiv.Perm (Fin w.1), ∀ i : Fin w.1, (i.val:ℝ) ≤ w.1 * stamp w (e i) ∧
    (w.1:ℝ) * stamp w (e i) < (i.val:ℝ)+1

def measureAligned (d k : ℕ) := uniform (Times d k) (fun z => bit (Aligned (d := d) ⟨k,z⟩))

theorem dense_aligned (hw : d < w.1) : Aligned w := by
  refine ⟨Equiv.refl _,fun i => ?_⟩
  have hh := Nat.zero_lt_of_lt hw
  simp only [stamp,not_le.mpr hw,ite_false,Equiv.refl_apply,
    mul_div_cancel₀ _ (by positivity : (w.1:ℝ) ≠ 0)]
  exact ⟨le_rfl,by linarith⟩

theorem alignment (hk : 0 < k) (d : ℕ) :
    (k.factorial:ℝ)/(k:ℝ)^k ≤ measureAligned d k := by
  rcases le_or_gt k d with hd|hd
  · let b := ticks d / k
    have he : k*b = ticks d := Nat.mul_div_cancel' (Nat.dvd_factorial hk hd)
    have hb : 0 < b := Nat.div_pos (hd.trans (Nat.self_le_factorial d)) hk
    let S := univ.filter (fun z : Times d k => Aligned (d := d) ⟨k,z⟩)
    have hs : univ.image (fill he) ⊆ S := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      refine mem_filter.mpr ⟨mem_univ _,u.1.symm,fun i => ?_⟩
      simpa only [stamp,hd,ite_true,fill,Equiv.apply_symm_apply] using arrange_even hk hd hb he u.2 i
    have hg := card_le_card hs
    rw [card_image_of_injective _ (fill_inj he),card_univ,Fintype.card_prod,Fintype.card_perm,
      Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hg
    have hcast : (ticks d:ℝ)^k = (k:ℝ)^k*b^k := by
      rw [← mul_pow]
      exact_mod_cast congrArg (· ^k) he.symm
    change _ ≤ (∑ z : Times d k, bit (Aligned (d := d) ⟨k,z⟩)) / (Fintype.card (Times d k):ℝ)
    unfold bit
    rw [sum_boole,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,
      hcast,le_div_iff₀ (by positivity),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast hg
  have he (v : Times d k) : bit (Aligned (d := d) ⟨k,v⟩) = 1 := bit_true (dense_aligned hd)
  rw [measureAligned,show (fun z : Times d k => bit (Aligned (d := d) ⟨k,z⟩)) =
    fun _ => 1 from funext he,Mean.const]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.factorial_le_pow k)

theorem aligned_budget (hk : 0 < k) (d : ℕ) :
    exp (-(k:ℝ)) ≤ measureAligned d k := by
  have hh := Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k
  apply le_trans _ (alignment hk d)
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm _ (exp _),
    ← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact (div_le_iff₀ (by positivity)).mp hh

end QXY.Mosaic
