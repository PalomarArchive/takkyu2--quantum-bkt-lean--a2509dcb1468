module

public import QXY.StoredChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Run one geometric scale while preserving all period tests on the previous scale. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Cluster

open QXY.Ray QXY.Rough

open QXY.Rings

variable {n d r k h D m : ℕ} {x y z : Site n} {A B F : Finset (Site n)}
variable {u v : Plane} {s : Site n → Site n}
variable {R b : ℕ} {i j : Label n}
variable {M : Ground n} {U V : Device} {E K : ℝ} {t : Chance} {P : Finset (Site n) → ℝ}
variable {G : Rules}

variable {E' K' w : ℝ} {H : ℕ} {Q : Finset (Label n) → ℝ}

def Available (M : Ground n) (U : Device) (r h : ℕ) (t : Chance) :=
  ∀ x : Site n, ∃ f, Probe x r h f ∧ Split M (curl n (U f)) t

theorem push_step (ht : Timing d k h r b D R)
    (hj : Cap r h w) (hr : D+2*h-1 ≤ H)
    (he : E*w^2 ≤ E') (hl : K*(1+2*w) ≤ K') (hn : d-k < side n)
    (hs : Shift k s) (hu : Control n D E K U)
    (ha : Available M U r h t)
    (hq : ∀ V, Control n H E' K' V → ∀ Y, Plan M V (coverPins id Y R) (Q Y))
    (X : Finset (Label n)) :
    Plan M U (coverPins s X r) (swarm d k t X Q) := by
  let A := X.toLeft
  let B := X.toRight
  have hm := ht.margin
  have hi : Set.InjOn s (trials d A B) := test_inj hs (by omega)
  have hx : Apart (d-k) ((trials d A B).image s) := test_apart hs (by omega)
  have h₁ : h+b ≤ d-k+1 := by have := ht.stop; omega
  have h₂ : 2*h+D ≤ d-k+2 := by have := ht.slow; omega
  have h₃ : Loaded M U (holdBack d r s A B) ((trials d A B).image s) r h t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨f,hf,he⟩ := ha (s x)
    exact ⟨f,hf,back_admits hs ht.width (test_iff.mp hx) hf,he⟩
  have h₄ (Y : Finset (Site n)) :
      Plan M U (Buffered (holdBack d r s A B) ((trials d A B).image s)
        (selected (trials d A B) s Y) [] r b) (Q (renew d k A B Y)) := by
    have hy : Apart (d-k) (freed d s A B Y) := by
      have hsub : freed d s A B Y ⊆ (trials d A B).image s :=
        image_mono s sdiff_subset
      exact fun _ hv _ hw => hx _ (hsub hv) _ (hsub hw)
    obtain ⟨V,hv,hc⟩ := hu.advance hj ht.live (by omega) h₂ hn hy hr he hl
    refine (hq _ hc (renew d k A B Y)).pull fun f hf hg =>
      ⟨hv.usable hf,store_checks ht hs hv hf hg⟩
  exact (release (P:=fun Y => Q (renew d k A B Y)) h₃ hu hi hx h₁ ht.size ht.slow h₄).weaken
    fun _ _ => region_weaken s X d r

end QXY.Cluster
