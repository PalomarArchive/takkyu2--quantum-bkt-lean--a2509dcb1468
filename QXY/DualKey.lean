module

public import QXY.TileCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A torus bond labels the horizontal or vertical edge in at most one tile. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Rings

open QXY.Ray

open QXY.Rough
variable {m h r n : ℕ} {x y u v : Plane} {z a b : ℝ}
variable {f g : Plane → ℝ} {L w : ℝ}
variable {p : ℤ} {A : Finset (Site n)} {c d : Site n} {e : Edge} {q : Bond n}


def delta (b : Bool) := if b then unitH else unitV
def top (e : Edge) : Plane := (max e.1.1 e.2.1, max e.1.2 e.2.2)
def horiz (e : Edge) : Bool := decide (e.1.1 ≠ e.2.1)
def key (j : Site n × Edge) : Bond n :=
  (project n (pick j.1+top j.2),horiz j.2)

def Represents (x : Plane) (b : Bool) (e : Edge) :=
  e = (x,x-delta b) ∨ e = (x-delta b,x)

variable {i : Bool}

theorem Represents.decode (h : Represents x i e) : top e = x ∧ horiz e = i := by
  rcases h with rfl|rfl <;> cases i <;>
    simp [top,horiz,delta,unitH,unitV]; omega

theorem asEdge (h : neighbor e.1 e.2) : Represents (top e) (horiz e) e := by
  have hc : ∃ x i, Represents x i e := by
    unfold neighbor stepTo at h
    rcases h with h|h
    · rcases h with h|h
      · exact ⟨e.2,true,.inr (Prod.ext (Prod.ext (by simp [delta,unitH]; omega)
          (by simp [delta,unitH]; omega)) rfl)⟩
      exact ⟨e.2,false,.inr (Prod.ext (Prod.ext (by simp [delta,unitV]; omega)
        (by simp [delta,unitV]; omega)) rfl)⟩
    rcases h with h|h
    · exact ⟨e.1,true,.inl (Prod.ext rfl (Prod.ext (by simp [delta,unitH]; omega)
        (by simp [delta,unitH]; omega)))⟩
    exact ⟨e.1,false,.inl (Prod.ext rfl (Prod.ext (by simp [delta,unitV]; omega)
      (by simp [delta,unitV]; omega)))⟩
  obtain ⟨x,i,hx⟩ := hc
  rwa [hx.decode.1,hx.decode.2]

theorem top_level (he : e ∈ edges h) : lev (top e) ≤ h := by
  obtain ⟨hs,hl⟩ := in_edges.mp he
  have hp := hs.lower.trans hl
  simp only [lev_eq] at hp hl
  rw [lev_eq]
  unfold top
  dsimp
  omega

theorem edge_eq {d : Edge} (he : e ∈ edges h) (hd : d ∈ edges h)
    (ht : top e = top d) (hi : horiz e = horiz d) : e=d := by
  have ha := (in_edges.mp he).1
  have hb := (in_edges.mp hd).1
  have hu := asEdge ha.1
  rw [ht,hi] at hu
  have hv := asEdge hb.1
  rcases hu with he'|he' <;> rcases hv with hd'|hd'
  · exact he'.trans hd'.symm
  · rw [he'] at ha
    rw [hd'] at hb
    exact (ha.opposite hb).elim
  · rw [he'] at ha
    rw [hd'] at hb
    exact (ha.opposite hb).elim
  exact he'.trans hd'.symm

theorem Spaced.key_inj (ha : Spaced A h) : Set.InjOn (@key n) ↑(A ×ˢ edges h) := by
  rintro ⟨c,e⟩ hj ⟨d,t⟩ hk he
  obtain ⟨hc,hu⟩ := mem_product.mp hj
  obtain ⟨hd,hv⟩ := mem_product.mp hk
  obtain ⟨hs,hi⟩ := Prod.mk.inj he
  obtain ⟨h₁,h₂⟩ := ha.one (c:=c) (d:=d) (x:=top e) (y:=top t)
    ⟨hc,top_level hu,hs⟩ ⟨hd,top_level hv,rfl⟩
  exact Prod.ext h₁ (edge_eq hu hv h₂ hi)

end QXY.Rings
