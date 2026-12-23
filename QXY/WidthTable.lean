module

public import QXY.TicketChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read packed natural-number witnesses and check each admissible degree against its immediate predecessor. -/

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

def scan (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => scan p m && p m

theorem scan_spec {p : ℕ → Bool} (h : scan p N = true) (hm : m < N) : p m = true := by
  induction N with
  | zero => omega
  | succ n ih =>
    obtain ⟨he,hl⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases eq_or_ne m n with hh|hh
    · rwa [hh]
    exact ih he (by omega)

def readRow : List ℕ → ℕ → ℕ
  | [],_ => 0
  | a::_,0 => a
  | _::l,n+1 => readRow l n

def item (s n j : ℕ) := (n >>> (j*s)) % (1 <<< s)

structure Panel where
  lo : ℕ
  hi : ℕ
  span : ℕ
  levels : List ℕ

namespace Panel
variable (P : Panel)

def lower := (P.lo:ℝ)/100000
def upper := (P.hi:ℝ)/100000
def low : RQ := ⟨P.lo,100000⟩
def high : RQ := ⟨P.hi,100000⟩
def pitch : RQ := ⟨1,393⟩
def inactive : RQ := ⟨59,100⟩
def width (N m : ℕ) : RQ := if m = 0 then RQ.nat N else
    ⟨item 24 (readRow P.levels N) (2*m),10000⟩
def rate (N m : ℕ) : RQ := ⟨item 24 (readRow P.levels N) (2*m+1),1000000⟩
def top (N : ℕ) := item 24 (readRow P.levels N) 0

def inspect (N m : ℕ) : Bool :=
  ticketTest N P.low P.high pitch inactive (P.width N m) (P.rate N m) &&
  (decide (P.top N ≤ m+1) ||
    rungTest N m P.high pitch inactive (P.width N m) (P.width N (m+1)))

def stripe (N : ℕ) := scan (P.inspect N) (P.top N)

def Checked := ∀ N ≤ P.span, P.stripe N = true

theorem lowQ : P.low.Is P.lower := fun _ => by simp [low,lower,RQ.value]
theorem highQ : P.high.Is P.upper := fun _ => by simp [high,upper,RQ.value]
theorem meshQ : pitch.Is (1/393) := fun _ => by norm_num [pitch,RQ.value]
theorem seedQ : inactive.Is (59/100) := fun _ => by norm_num [inactive,RQ.value]

abbrev Pass := Cell P.lower P.upper (1/393) (59/100)

theorem active (hh : P.Pass) (hc : P.Checked) (hn : N ≤ P.span) (hm : m < P.top N) :
    Ladder N P.upper (1/393) (59/100) m (P.width N m).value := by
  induction m with
  | zero =>
    simp only [width,ite_true,RQ.value,RQ.nat,Nat.cast_one,div_one]
    exact .start
  | succ m ih =>
    have hg := scan_spec (p:=P.inspect N) (hc _ hn) (show m < P.top N by omega)
    simp only [inspect,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hg
    have ht := ih (by omega)
    exact .next ht (rung_valid P.highQ meshQ seedQ (RQ.exact_val _) (RQ.exact_val _)
      hh ht.width (hg.2.resolve_left (by omega)))

theorem ticket (hh : P.Pass) (hc : P.Checked) (hn : N ≤ P.span) (hm : m < P.top N) :
    Ticket N m P.lower P.upper (1/393) (59/100) (P.rate N m).value := by
  have ht := scan_spec (p:=P.inspect N) (hc _ hn) hm
  exact ticket_valid P.lowQ P.highQ meshQ seedQ (RQ.exact_val _) (RQ.exact_val _)
    hh (RQ.nn _) (P.active hh hc hn hm) (Bool.and_eq_true _ _ |>.mp ht).1

theorem legal (hh : P.Pass) (hc : P.Checked) (hn : N ≤ P.span) (hm : m ≤ P.top N) :
    Legal N m P.lower P.upper (1/393) (59/100) := by
  cases m with
  | zero => exact Or.inl rfl
  | succ m => exact (P.ticket hh hc hn hm).legal

end Panel

end QXY.Cascade
