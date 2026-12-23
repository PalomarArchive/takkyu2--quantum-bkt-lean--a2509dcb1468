module

public import QXY.WidthChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two independent endpoint checks for the last insertion at a given degree. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cascade

open QXY.Mark QXY.Ray QXY.Polar

variable {I : Type} {S T A B : Finset I} {i j : I} {w f g e d : I → ℝ} {b : I → I → ℝ}
    {m l : ℕ} {x y z : ℝ}
variable {M u r p a v D R : ℝ} {q φ ψ : Finset I → ℝ} {F : Mark.Field I}
  {t : I → ℝ} {k : I}
open Real
variable {W G C P V H L U : ℝ}

variable {N J K D₀ m₀ k₀ : ℕ} {a₀ : ℝ}
variable {A' B' C' X Y Z : RQ} {a₁ a₂ b₁ b₂ : ℝ}

open RQ

def ticketTest (N : ℕ) (L A H U W P : RQ) : Bool :=
  (A+H*W).smaller (nat 1) &&
    (U*(A.lastFee H W).boundExp).sqr.smaller A.rad &&
    ((P*(A.earn H W (nat (N-1))).boundExp).sqr * L.rad).below U.sqr

theorem ticket_valid (hl : C'.Is a₀) (ha : X.Is a) (hh : Y.Is H)
    (hu : Z.Is u) (hw : A'.Is W) (hv : B'.Is p)
    (hc : Cell a₀ a H u) (hp : 0 ≤ p) (hN : Ladder N a H u m W)
    (ht : ticketTest N C' X Y Z A' B' = true) : Ticket N m a₀ a H u p := by
  simp only [ticketTest,Bool.and_eq_true] at ht
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := ht
  have hr := (ha.add (hh.mul hw)).lt one h₁
  have he : |a| < 1 := by rw [abs_of_nonneg hc.nn]; exact hc.ceiling
  have hz : |a+H*W| < 1 := by
    rw [abs_of_nonneg (add_nonneg hc.nn
      (mul_nonneg hc.pitch ((Nat.cast_nonneg _).trans hN.width)))]
    exact hr
  have hd := (hu.above.mul (ha.lastFee hh hw he hz).expBound).sqr.lt ha.rad h₂
  rw [← amp_square he] at hd
  refine ⟨W,⟨hN,hr,lt_of_pow_lt_pow_left₀ 2 (exp_pos _).le hd⟩,hp,?_⟩
  have hg := ha.earn hh hw (whole (N-1)) he hz
  have hq := ((hv.above.mul hg.expBound).sqr.mul hl.rad.above).le hu.sqr h₃
  have hx : |a₀| < 1 := by rw [abs_of_nonneg hc.base]; exact hc.order.trans_lt hc.ceiling
  rw [← amp_square hx,← mul_pow,mul_assoc,← exp_add,add_comm _ (logAmp a₀)] at hq
  exact le_of_sq_le_sq hq hc.blank.le

theorem Ticket.weaken (ht : Ticket N m a₀ a H u p)
    (hv : 0 ≤ v) (hp : v ≤ p) : Ticket N m a₀ a H u v := by
  obtain ⟨W,h,_,hg⟩ := ht
  exact ⟨W,h,hv,(mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans hg⟩

theorem Ticket.legal (ht : Ticket N m a₀ a H u p) : Legal N (m+1) a₀ a H u :=
  Or.inr (ht.weaken le_rfl (by obtain ⟨_,_,h,_⟩ := ht; exact h))

end QXY.Cascade
