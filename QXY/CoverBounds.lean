module

public import QXY.SheetBlock

/-! Double-cover estimates, directly from the two mixed-basis expansions. No restriction
on the graph size, the number of crossed bonds, or the parity of the periods. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset NormedSpace Complex
open scoped ComplexConjugate

namespace QXY

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {g : Net E X} {c : ℝ}

def quarterTags (s : E → Bool) : Tags E := fun p => if s p.1 then chirality p.2 else 1

omit [Fintype E] in
theorem quarter_paired (s : E → Bool) : Paired (quarterTags s) := by
  intro e b
  cases b <;> cases h : s e <;> simp [quarterTags,h,chirality]

omit [Fintype E] in
theorem opp_eq (s : E → Bool) :
    oppTags s = separateTags (quarterTags s) (fun a => conj (quarterTags s a)) := by
  funext ⟨⟨e,j⟩,b⟩
  cases j <;> cases b <;> cases h : s e <;>
    simp [oppTags,opposite,quarterTags,chirality,separateTags,h]

omit [Fintype E] in
theorem sign_cases (s : E → Bool) (p : BlockIndex E) : signs s p = 1 ∨ signs s p = -1 := by
  unfold signs reflectSign; split <;> simp

theorem reflect_Z (m : ℕ) (c : ℝ) (g : Net E X) (s : E → Bool) (u : Tags E) :
    realZ c (sheetBlock m g (plainSheets E)) (fun p => signs s p * u p.1) =
      netZ m c (cover g s) (common u) := by
  rw [realZ,sheet_reflect,cover_trace]

theorem reflect_neutral (m : ℕ) (c : ℝ) (g : Net E X) (s : E → Bool) :
    realZ c (sheetBlock m g (plainSheets E)) (signs s) =
      netZ m c (cover g s) (neutral _) := by
  have he := reflect_Z m c g s (neutral E)
  rw [show (fun p => signs s p * neutral E p.1) = signs s by funext p; exact mul_one _] at he
  exact he

theorem plain_Z (h : NoLoop g) (m : ℕ) (c : ℝ) {u : Tags E} (hu : Paired u) :
    realZ c (sheetBlock m g (plainSheets E)) (fun p => u p.1) = netZ m c g u ^ 2 := by
  rw [realZ,sheet_plain,← cover_trace,plain_square m c h hu]

theorem cover_upper (h : NoLoop g) (hc : 0 ≤ c) (m : ℕ) (s : E → Bool) :
    netZ m c (cover g s) (neutral _) ≤ netZ m c g (neutral _) ^ 2 := by
  rw [← reflect_neutral,← plain_Z h _ _ (neutral_paired E)]
  apply realZ_upper hc (block_good m g (plainSheets E))
  intro p
  rcases sign_cases s p with e|e <;> simp [e]

theorem cover_lower (h : NoLoop g) (hc : 0 ≤ c) (m : ℕ) (s : E → Bool) :
    netZ m c g (quarterTags s) ^ 2 ≤ netZ m c (cover g s) (neutral _) := by
  have hu := quarter_paired s
  have hv : Paired (fun a => conj (quarterTags s a)) := by
    intro e b
    exact congrArg (conj : ℂ → ℂ) (hu e b)
  have hz := realZ_upper hc (block_good m g s) (u := rotations s) (fun p => by
    unfold rotations rotateSign; split <;> simp)
  rw [realZ,realZ,sheet_rotate,sheet_switch,← cover_trace,← cover_trace] at hz
  rw [opp_eq s,plain_partition m c h hu hv,netZ_conj, ← sq] at hz
  refine hz.trans (netZ_upper hc m _ ?_)
  rw [← opp_eq s]
  rintro ⟨⟨e,j⟩,b⟩
  cases j <;> cases b <;> cases h' : s e <;> simp [oppTags,opposite,h',chirality]

theorem cover_loss (h : NoLoop g) (hc : 0 ≤ c) (m : ℕ) (s : E → Bool)
    {u : Tags E} (hu : Paired u) (hn : ∀ a, ‖u a‖ ≤ 1) :
    netZ m c (cover g s) (neutral _) - netZ m c (cover g s) (common u) ≤
      netZ m c g (neutral _) ^ 2 - netZ m c g u ^ 2 := by
  rw [← reflect_neutral, ← reflect_Z, ← plain_Z h _ _ (neutral_paired E), ← plain_Z h _ _ hu]
  exact realZ_loss (u := fun p : BlockIndex E => u p.1) hc (block_good m g (plainSheets E)) (fun p => hn p.1) (sign_cases s)

end QXY
