module

public import QXY.Translate
public import QXY.PinPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-site condition for controlling the symmetrized loss at a tilted endpoint. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray QXY.Rough Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}
  {c : ℝ} {A : Op m n}

namespace Tilt

variable {t : Tilt m} {δ : ℝ}

def Admissible (t : Tilt m) (δ : ℝ) :=
  ∀ i j : Digit m, i.val = j.val+1 →
    (1+δ)/2*(t.y i^2+t.y j^2)*plus m i j ≤
      spin m*(t.y i*t.y j)+δ*(24/25)*plus m i j

theorem rise (ht : t.Admissible δ) (i j : Digit m) :
    (1+δ)/2*(t.y i^2+t.y j^2)*plus m i j ≤
      t.active.pull (plus m) i j+δ*(24/25)*plus m i j := by
  rw [active_plus]
  split
  · exact ht i j ‹_›
  next h => simp [plus,h]

theorem one_end (ht : t.Admissible δ) (hh : hit x a) (i j : Digit m) :
    (1+δ)/2*((t.active.input*localHop m x a) i j+(localHop m x a*t.active.input) i j) ≤
      t.active.pull (localHop m x a) i j + δ*(24/25)*localHop m x a i j := by
  rw [active_input,diagonal_mul,mul_diagonal,mul_comm _ (t.y j^2),← add_mul,← mul_assoc]
  rcases hh with h|h
  · subst x; rw [local_src,active_minus,transpose_apply,add_comm (t.y _^2)]
    exact rise ht j i
  subst x; rw [local_dst]
  exact rise ht i j

variable (t)

def gates (S : Finset (Site n)) := t.active.exhibit S
def bars (S : Finset (Site n)) := t.stay.exhibit S

theorem gate_input (S : Finset (Site n)) : (t.bars S).input = (t.gates S).input := by
  rw [bars,gates,Mixer.exhibit_input,Mixer.exhibit_input,stay_input,active_input]

theorem gate_sym (S : Finset (Site n)) : (t.gates S).input.IsSymm := by
  rw [Mixer.pull_one,IsSymm,transpose_sum]
  simp only [transpose_mul,transpose_transpose]

theorem gate_agree (K : Mixer (Digit m)) (ha : a ∉ incident S) :
    (K.exhibit S).pull (hop m a) = (K.exhibit S).input * hop m a ∧
    (K.exhibit S).pull (hop m a) = hop m a * (K.exhibit S).input := by
  rw [hop_tensor,Mixer.exhibit_pull,Mixer.exhibit_input,tensor_mul,tensor_mul]
  rw [touch_iff,not_or] at ha
  constructor <;> congr 1 <;> funext x <;> by_cases hx : x ∈ S
  · rw [local_away m x a (fun h => ha.2 (h ▸ hx)) (fun h => ha.1 (h ▸ hx))]
    simp [hx,Mixer.input]
  · simp [hx]
  · rw [local_away m x a (fun h => ha.2 (h ▸ hx)) (fun h => ha.1 (h ▸ hx))]
    simp [hx,Mixer.input]
  simp [hx]

theorem bars_live (S : Finset (Site n)) (a : Arc n) :
    (t.bars S).pull (live S m a) = (t.gates S).input * live S m a := by
  rw [← gate_input,live]
  split
  · simp [Mixer.pull]
  next h => exact (gate_agree t.stay h).1

theorem erase_far (h : Sparse S) (hh : hit x a) (hx : x ∈ S) :
    a ∉ incident (S.erase x) := by
  rw [touch_iff,not_or]
  rcases hh with rfl|rfl
  · exact ⟨notMem_erase _ _,mt (mem_of_mem_erase) (h a hx)⟩
  exact ⟨fun hs => h a (mem_of_mem_erase hs) hx,notMem_erase _ _⟩

end Tilt

end QXY.Polar
