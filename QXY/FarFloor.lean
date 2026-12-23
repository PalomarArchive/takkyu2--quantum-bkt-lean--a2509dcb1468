module

public import QXY.TransferTail
public import QXY.StairTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rank estimate on the first 240 amplitudes followed by a uniform bound. -/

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


variable {h : ℝ} {k' t' : ℕ} {l' : List ℕ}
def bands (t D : ℕ) : ℕ → List ℕ → ℕ
  | k, [] => 300^(D-k)
  | k, j :: l => j^t*bands t D (k+t) l


theorem step_bands (hl : ReadySteps a h t' D₀ k' l') :
    SlopeFloor a h (3/10) D₀ k' ((bands t' D₀ k' l':ℝ)/1000^(D₀-k')) := by
  induction l' generalizing k' with
  | nil =>
    rw [bands,Nat.cast_pow,Nat.cast_ofNat,← div_pow,show (300:ℝ)/1000 = 3/10 by norm_num,← one_mul ((3/10:ℝ)^_)]
    exact floor_last (by norm_num) hl.fit
  | cons j l' ih =>
    rw [ReadySteps] at hl
    have hp := hl.2.fit
    have he : (↑(bands t' D₀ k' (j::l')):ℝ) / 1000^(D₀-k') =
        (j/1000:ℝ)^t' * (bands t' D₀ (k'+t') l' / (1000^(D₀-(k'+t')):ℝ)) := by
      rw [bands,Nat.cast_mul,Nat.cast_pow,div_pow,div_mul_div_comm,← pow_add]
      rw [show t'+(D₀-(k'+t'))=D₀-k' by omega]
    rw [he]
    intro I F S e t₁ c h₀ h₁ h₂ h₃
    exact floor_step (by positivity) hp hl.1 (ih hl.2) c h₀ h₁ h₂ h₃


def digits := [932,911,886,858,825,788,745,696,640,573,493,390]
def capital := bands 20 240 0 digits

theorem far_floor : SlopeFloor (31/100) (1/393) (3/10) 240 0
    ((capital:ℝ)/1000^240) := by
  apply step_bands (t':=20) (l':=digits)
  norm_num [ReadySteps,digits]

end Book

end QXY.Cascade
