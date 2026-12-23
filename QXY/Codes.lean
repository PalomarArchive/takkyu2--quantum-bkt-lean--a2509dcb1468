module

public import QXY.WindTrail

/-! Each witness is charged to a word of k choices from a four-letter alphabet. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY

variable {m n k : ℕ}

abbrev Code (k : ℕ) := Fin k → Bool × Bool

theorem card_code (k : ℕ) : Fintype.card (Code k) = 4^k := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

def chooseArc (x : Site n) (d : Bool × Bool) : Arc n :=
  ((if d.2 then x - step d.1 else x, d.1), d.2)

theorem choose_src (a : Arc n) : chooseArc (src a) (a.1.2,a.2) = a := by
  rcases a with ⟨⟨x,i⟩,b⟩
  cases b <;> simp [chooseArc, src, tip]

def follow (x : Site n) : (k : ℕ) → Code k → List (Arc n)
  | 0, _ => []
  | k+1, d =>
    let a := chooseArc x (d 0)
    a :: follow (dst a) k (Fin.tail d)

theorem follow_length (x : Site n) (d : Code k) : (follow x k d).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [follow, List.length_cons, ih]

theorem Walk.code {x y : Site n} {v : List (Arc n)}
    (h : Walk x v y) (hk : k ≤ v.length) :
    ∃ d : Code k, (follow x k d).Sublist v := by
  induction k generalizing v x with
  | zero => exact ⟨fun _ => (false,false),List.nil_sublist _⟩
  | succ k ih =>
    cases h with
    | nil => simp at hk
    | @cons a u y h =>
      obtain ⟨d, hd⟩ := ih h (by simpa using hk)
      refine ⟨Fin.cons (a.1.2,a.2) d, ?_⟩
      rw [follow, Fin.cons_zero, Fin.tail_cons, choose_src]
      exact hd.cons_cons _

theorem open_code (x : Site n) (u : List (Arc n))
    (ht : (chain m u * pair m 0 x).trace ≠ 0) :
    ∃ d : Code (R x), (follow (0 : Site n) (R x) d).Nodup ∧
      follow (0 : Site n) (R x) d ⊆ u := by
  have h : Routes u 0 x := fun f => pair_transfer f ht
  obtain ⟨v,hv,hw,nd,_⟩ := h.trail
  obtain ⟨d,hd⟩ := hw.code (k := R x) (by simpa [R_zero] using hw.length)
  exact ⟨d,nd.sublist hd,fun _ h' => hv (hd.subset h')⟩

theorem closed_code (i : Bool) (u : List (Arc n))
    (ht : (chain m u).trace ≠ 0) (hw : wind i u ≠ 0) :
    ∃ p : Site n × Code (side n), (follow p.1 (side n) p.2).Nodup ∧
      follow p.1 (side n) p.2 ⊆ u := by
  obtain ⟨x,v,hv,g,nd,hk⟩ := winding_trail i (fun f => closed_transfer f ht) hw
  obtain ⟨d,hd⟩ := g.code hk
  exact ⟨(x,d),nd.sublist hd,fun _ h' => hv (hd.subset h')⟩

end QXY
