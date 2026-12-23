module

public import QXY.IncomeProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite checklist for the local payout certificate, including the cutoffs and both terminal conditions. -/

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
variable {panel : Panel} {b₀ j₀ n₀ l₀ : ℕ}
namespace Book
variable {B₀ : Book} (R₀ : Book)


def baseAudit (c : ℕ) : Bool :=
  R₀.panel.lo ≤ R₀.panel.hi && R₀.panel.hi < 100000 &&
  R₀.depth ≤ R₀.panel.span && R₀.panel.span ≤ R₀.long &&
  (R₀.panel.high+Panel.pitch*RQ.nat R₀.long).smaller (RQ.nat 1) &&
  R₀.layer R₀.long 0 == unitPrice && R₀.long == R₀.short+104 &&
  R₀.depth ≤ 60 && R₀.short ≤ 100 && R₀.taxOK c && c*100^(R₀.short+1) ≤ 139^(R₀.short+1)

def indexAudit : Bool :=
  scan (fun j => j ≤ R₀.panel.top j &&
    R₀.layer R₀.panel.span j ≤ R₀.credit 0 j &&
    R₀.net 0 j ≤ R₀.layer R₀.long j) (R₀.depth+1) &&
  scan (fun j => decide (R₀.panel.top j ≤ R₀.depth)) (R₀.panel.span+1)

def eraseAudit := scan (fun k => R₀.eraseRow (R₀.panel.span+k+1))
  (R₀.long-R₀.panel.span)
def forwardAudit := scan R₀.bookOK (R₀.panel.span+1)
def reverseAudit := scan (fun b => scan (R₀.backOK b) (R₀.depth+1)) R₀.short
def priceAudit (c : ℕ) := scan (R₀.lossOK c) (R₀.short+1)

theorem certify (c : ℕ) (hh : R₀.panel.Checked)
    (h₁ : R₀.baseAudit c = true) (h₂ : R₀.indexAudit = true)
    (h₃ : R₀.eraseAudit = true) (h₄ : R₀.forwardAudit = true)
    (h₅ : R₀.reverseAudit = true) (h₆ : R₀.priceAudit c = true) : R₀.Certified := by
  simp only [baseAudit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h₁
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hu⟩,hd⟩,hk⟩,he⟩,hs⟩,ho⟩,hp⟩,hy⟩,ht⟩,hv⟩ := h₁
  rw [indexAudit,Bool.and_eq_true] at h₂
  have hx (j : ℕ) (hj : j ≤ R₀.depth) := scan_spec h₂.1 (Nat.lt_succ_of_le hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hx
  refine ⟨?_,hh,⟨hd,fun j hj => (hx j hj).1.1⟩,
    fun _ hb => scan_spec h₄ (Nat.lt_succ_of_le hb),
    ⟨hk,(R₀.panel.highQ.add (Panel.meshQ.mul (RQ.whole _))).lt RQ.one he,
      fun _ hj => (hx _ hj).1.2,fun _ hj => of_decide_eq_true
        (scan_spec h₂.2 (Nat.lt_succ_of_le hj)),?_⟩,
    ⟨fun _ hj => scan_spec (p:=fun b => scan (R₀.backOK b) (R₀.depth+1)) h₅ hj,fun _ hj => (hx _ hj).2⟩,
    ⟨c,ht,hv,fun _ hj => scan_spec h₆ (Nat.lt_succ_of_le hj)⟩,hs,ho,hp,hy⟩
  · unfold Panel.Pass Panel.lower Panel.upper
    refine ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast hl) (by norm_num),
      (div_lt_one (by norm_num)).mpr (by exact_mod_cast hu),by norm_num,by norm_num⟩
  intro k hku hkl
  have hh := scan_spec (p:=fun j => R₀.eraseRow (R₀.panel.span+j+1)) h₃
    (m:=k-R₀.panel.span-1) (by omega)
  rwa [show R₀.panel.span+(k-R₀.panel.span-1)+1=k by omega] at hh

end Book

end QXY.Cascade
