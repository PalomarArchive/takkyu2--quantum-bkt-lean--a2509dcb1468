module

public import QXY.SpinRep
public import QXY.TraceReduction

/-! The two-replica local trace equals the difference of degree M and M-2 symmetric traces.
Degree M = 1 is the separate two-spin fundamental identity. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace QXY

def monomial (w : List Letter) (z : Bool → ℂ) := (w.map (fun a => z a.1)).prod

theorem eval_diagonal {D : Type} [Fintype D] [DecidableEq D] (T : Letter → Mat D ℂ)
    (f : D → Bool → ℂ) (h : ∀ b, T (b,.z) = diagonal (fun p => f p b))
    {w : List Letter} (hw : ∀ a ∈ w, a.2 = .z) :
    evalWord T w = diagonal (fun p => monomial w (f p)) := by
  induction w with
  | nil => simp [evalWord,monomial]
  | cons a w ih =>
    obtain ⟨b,x⟩ := a
    have hx : x = .z := hw (b,x) List.mem_cons_self
    subst x
    change T (b,.z) * evalWord T w = _
    rw [h,ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)),diagonal_mul_diagonal]
    rfl

theorem physical_diag (m : ℕ) {w : List Letter} (hw : ∀ a ∈ w, a.2 = .z) :
    (evalWord (physical m) w).trace = ∑ p : Grid (m+1), monomial w (wtGrid p) := by
  rw [eval_diagonal _ wtGrid (physical_z m) hw,trace_diagonal]

theorem fundamental_lift_z (k : ℕ) (b : Bool) :
    act k (fundamental (b,.z)) = diagonal (fun x : Multi k Color =>
      wtGrid (margins (populations x)) b) := by
  rw [fundamental_z,act_diag]
  congr 1
  funext x
  rw [← weighted_population x, weight_margins]

theorem fundamental_diag (k : ℕ) {w : List Letter} (hw : ∀ a ∈ w, a.2 = .z) :
    symTr k (acted k fundamental w) = weightSum k (monomial w) := by
  change symTr k (evalWord (fun l => act k (fundamental l)) w) = _
  rw [eval_diagonal _ (fun x => wtGrid (margins (populations x))) (fundamental_lift_z k) hw]
  exact symTr_counts (fun a => monomial w (wtGrid (margins a)))

def symGap {L : Type} (m : ℕ) (T : L → Mat Color ℂ) (w : List L) :=
  match m with
  | 0 => symTr 1 (acted 1 T w)
  | k+1 => symTr (k+2) (acted (k+2) T w) - symTr k (acted k T w)

theorem symGap_cyclic (m : ℕ) : CyclicWord (symGap m fundamental) := by
  cases m with
  | zero => exact cyclic_symTr fundamental_action _
  | succ k => exact (cyclic_symTr fundamental_action (k+2)).sub (cyclic_symTr fundamental_action k)

theorem spin_trace_identity (m : ℕ) (w : List Letter) :
    (evalWord (physical m) w).trace = symGap m fundamental w := by
  apply (cyclic_trace (physical_action m)).ext (symGap_cyclic m) _ w
  intro u hu
  rw [physical_diag m hu]
  cases m with
  | zero => rw [symGap, fundamental_diag 1 hu,weight_base]
  | succ k =>
    rw [symGap,fundamental_diag _ hu,fundamental_diag _ hu,weight_step,add_sub_cancel_right]

end QXY
