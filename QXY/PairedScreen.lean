module

public import QXY.FastReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum only count pairs with both directions small, a short reverse slot, or no reverse slot. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Mark

open QXY.Ray QXY.Pulse

def PairOK (p q : ℕ) := (p ≤ 42 ∧ q ≤ 42) ∨ (p ≤ 64 ∧ q ≤ 14) ∨
  (p ≤ 14 ∧ q ≤ 64) ∨ p = 0 ∨ q = 0

theorem pair_swap (p q : ℕ) : PairOK p q ↔ PairOK q p := by unfold PairOK; omega

def pairedCount (r : ℕ × ℕ) := allot r.1*allot r.2*bit (PairOK r.1 r.2)

theorem paired_nn (r : ℕ × ℕ) : 0 ≤ pairedCount r :=
  mul_nonneg (mul_nonneg (allot_pos _).le (allot_pos _).le) (bit_nn _)

theorem paired_swap (p q : ℕ) : pairedCount (p,q) = pairedCount (q,p) := by
  simp only [pairedCount,pair_swap p q,mul_comm (allot p)]

theorem paired_le (p q : ℕ) : pairedCount (p,q) ≤ three p*three q :=
  (mul_le_of_le_one_right (mul_nonneg (allot_pos p).le (allot_pos q).le) (bit_le _)).trans
    (mul_le_mul (allot_le p) (allot_le q) (allot_pos q).le (three_pos p).le)

def netRef (j : ℤ) := ∑' k : ℕ, pairedCount (j.natAbs+k,k)

theorem net_series (j : ℕ) :
    HasSum (fun k : ℕ => pairedCount (j+k,k)) (netRef j) := by
  rw [netRef,Int.natAbs_natCast]
  exact (Summable.of_nonneg_of_le (fun k => paired_nn _) (fun k => paired_le ..)
    (reference_series j).summable).hasSum

theorem pair_push : Push pairedCount (fun z => (z.1:ℤ)-z.2) netRef := by
  intro j
  rcases show j = (j.natAbs:ℤ) ∨ j = -(j.natAbs:ℤ) by omega with h|h
  · let e := fun k : ℕ => (j.natAbs+k,k)
    have hi : Function.Injective e := fun _ _ he => congrArg Prod.snd he
    apply (hi.hasSum_iff ?_).mp
    · have he : netRef j = netRef j.natAbs := by rw [netRef,netRef,Int.natAbs_natCast]
      rw [he]
      exact (net_series _).congr_fun fun k => by
        simp only [Function.comp_apply,e,bit_true (show ((↑(j.natAbs+k):ℤ)-k) = j by omega),mul_one]
    rintro ⟨x,y⟩ hy
    have hn : (x:ℤ)-y ≠ j := fun h₁ => hy ⟨y,Prod.ext (by dsimp [e]; omega) rfl⟩
    simp [bit,hn]
  let e := fun k : ℕ => (k,j.natAbs+k)
  have hi : Function.Injective e := fun _ _ he => congrArg Prod.fst he
  apply (hi.hasSum_iff ?_).mp
  · have he : netRef j = netRef j.natAbs := by rw [netRef,netRef,Int.natAbs_natCast]
    rw [he]
    exact (net_series _).congr_fun fun k => by
      simp only [Function.comp_apply,e,bit_true (show (k:ℤ)-↑(j.natAbs+k) = j by omega),mul_one,paired_swap (j.natAbs+k) k]
  rintro ⟨x,y⟩ hy
  have hn : (x:ℤ)-y ≠ j := fun h₁ => hy ⟨x,Prod.ext rfl (by dsimp [e]; omega)⟩
  simp [bit,hn]

theorem net_ref_le (j : ℕ) : netRef j ≤ reference j :=
  hasSum_le (fun k => paired_le (j+k) k) (net_series j) (reference_series j)

theorem allot_zero : allot 0 = 1 := by simp [allot,shareAt,poisson]

theorem netRef_low (j : ℕ) : allot j ≤ netRef j := by
  have h := (net_series j).summable.le_tsum 0 (fun _ _ => paired_nn _) |>.trans_eq
    (net_series j).tsum_eq
  simpa [pairedCount,allot_zero,bit,PairOK] using h

theorem netRef_pos (j : ℤ) : 0 < netRef j := by
  have he : netRef j = netRef j.natAbs := by rw [netRef,netRef,Int.natAbs_natCast]
  rw [he]
  exact (allot_pos _).trans_le (netRef_low _)

end QXY.Mark
