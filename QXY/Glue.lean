module

public import QXY.Rectangle
import Mathlib.Tactic.Ring

/-! Explicit bijections identifying the horizontal double cover with a single torus. -/

@[expose] public section
noncomputable section

open Classical

namespace QXY

abbrev twice (n : ℕ) := 2*n+4

theorem side_twice (n : ℕ) : side (twice n) = 2 * side n := by unfold twice side; omega

variable {n p : ℕ}

def glue (x : Coord n) (j : Bool) : Coord (twice n) :=
  ↑(x.val + if j then side n else 0 : ℕ)

theorem glue_val (x : Coord n) (j : Bool) :
    (glue x j).val = x.val + if j then side n else 0 := by
  have := x.val_lt
  rw [glue,ZMod.val_natCast_of_lt]
  rw [side_twice]; split <;> omega

theorem glue_inj : Function.Injective (fun a : Coord n × Bool => glue a.1 a.2) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  have h := congrArg ZMod.val e
  change (glue x i).val = (glue y j).val at h
  rw [glue_val,glue_val] at h
  have hx := x.val_lt
  have hy := y.val_lt
  cases i <;> cases j <;> simp at h <;>
    first | exact Prod.ext (ZMod.val_injective _ (by omega)) rfl | omega

theorem glue_next (x : Coord n) (j : Bool) :
    glue x (switchSheet (lastCoord x) j) + 1 = glue (x+1) j := by
  apply ZMod.val_injective
  have hx := x.val_lt
  rw [plus_one_val,glue_val,glue_val,plus_one_val,side_twice]
  cases j <;> by_cases h : x.val+1 = side n <;>
    simp only [lastCoord,switchSheet,decide_eq_true_eq,h,ite_true,ite_false,Bool.not_true,
      Bool.not_false,Bool.false_eq_true] <;> split <;> omega

theorem glue_last (x : Coord n) (j : Bool) :
    lastCoord (glue x (switchSheet (lastCoord x) j)) = (lastCoord x && !j) := by
  have hx := x.val_lt
  have hp : 0 < side n := by unfold side; omega
  unfold lastCoord switchSheet
  rw [glue_val,side_twice]
  cases j <;> simp only [decide_eq_true_eq, Bool.not_true,Bool.not_false,Bool.and_true,
    Bool.and_false] <;> split_ifs <;> simp_all [side] <;> omega

def glueSite (n p : ℕ) : (Rect n p × Bool) ≃ Rect (twice n) p :=
  Equiv.ofBijective (fun r => (glue r.1.1 r.2,r.1.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨⟨x,y⟩,b⟩ ⟨⟨u,v⟩,d⟩ h
      have he : (x,b) = (u,d) := glue_inj (congrArg Prod.fst h)
      have hv : y = v := congrArg Prod.snd h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rw [hv],
      by simp only [Rect,Coord,Fintype.card_prod,ZMod.card,Fintype.card_bool,side_twice]; ring⟩)

def glueBond (n p : ℕ) : (Edge n p × Bool) ≃ Edge (twice n) p :=
  Equiv.ofBijective (fun a => (glueSite n p (a.1.1,switchSheet (seamX a.1) a.2),a.1.2))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨⟨x,i⟩,b⟩ ⟨⟨y,j⟩,d⟩ h
      have he : (x,switchSheet (seamX (x,i)) b) = (y,switchSheet (seamX (y,j)) d) :=
        (glueSite n p).injective (congrArg Prod.fst h)
      have hij : i = j := congrArg Prod.snd h
      have hxy : x = y := congrArg Prod.fst he
      subst y j
      have hbd : b = d := by
        cases e : seamX (x,i) <;> simpa [e,switchSheet] using congrArg Prod.snd he
      rw [hbd],
      by simp only [Edge,Rect,Coord,Fintype.card_prod,ZMod.card,Fintype.card_bool,side_twice]; ring⟩)

theorem glue_net (a : Edge n p × Bool) (b : Bool) :
    glueSite n p (cover (gridNet n p) seamX a b) =
      gridNet (twice n) p (glueBond n p a) b := by
  obtain ⟨⟨⟨x,y⟩,i⟩,j⟩ := a
  cases b
  · rfl
  cases i
  · change (glue (x+1) j,y) = (glue x (switchSheet (lastCoord x) j) + 1,y)
    rw [glue_next]
  · rfl

theorem glue_angles (u v : ℝ) (a : Edge n p × Bool) :
    angles (2*u) v (glueBond n p a) =
    (if seamX a.1 && !a.2 then 2*u else 0) + (if seamY a.1 then v else 0) := by
  obtain ⟨⟨⟨x,y⟩,i⟩,j⟩ := a
  cases i
  · change (if lastCoord (glue x (switchSheet (lastCoord x) j)) then 2*u else 0) + 0 = _
    rw [glue_last]
    rfl
  · rfl

end QXY
