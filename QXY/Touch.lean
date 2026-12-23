module

public import QXY.Amplitude
public import QXY.Ginibre
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact count at an independent set and a bound on the size of its closed neighborhood. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace QXY.Polar

open QXY.Ray Matrix NormedSpace
variable {m n : ℕ} {σ τ : State m n} {i j : Digit m} {x : Site n} {a : Arc n} {S V : Finset (Site n)}

def Sparse (S : Finset (Site n)) := ∀ a : Arc n, src a ∈ S → dst a ∉ S

def spokes (S : Finset (Site n)) := univ.filter (fun a : Arc n => src a ∈ S)

def halo (S : Finset (Site n)) := S ∪ (spokes S).image dst

theorem spokes_card (S : Finset (Site n)) : (spokes S).card = 4*S.card := by
  let t := S ×ˢ (univ : Finset (Bool × Bool))
  let f (p : Site n × (Bool × Bool)) := chooseArc p.1 p.2
  have hs (p : Site n × (Bool × Bool)) : src (f p) = p.1 := by
    simp only [f,chooseArc,src]
    split <;> simp [tip]
  have hi : Function.Injective f := by
    intro p q he
    exact Prod.ext (((hs p).symm.trans (congrArg src he)).trans (hs q))
      (congrArg (fun a : Arc n => (a.1.2,a.2)) he)
  have h : t.image f = spokes S := by
    ext a
    simp only [spokes,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [hs]; exact (mem_product.mp hp).1
    intro ha
    exact ⟨(src a,(a.1.2,a.2)),mem_product.mpr ⟨ha,mem_univ _⟩,choose_src a⟩
  rw [← h,card_image_of_injective t hi]
  simp [t,card_product,Nat.mul_comm]

theorem sparse_card (h : Sparse S) : (incident S).card = 8*S.card := by
  have hi : Function.Injective (rev (n := n)) := Function.Involutive.injective rev_rev
  have hrev (a : Arc n) : a ∈ (spokes S).image rev ↔ dst a ∈ S := by
    constructor
    · rintro ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      rw [dst_rev]; exact (mem_filter.mp hb).2
    exact fun ha => mem_image.mpr ⟨rev a,mem_filter.mpr ⟨mem_univ _,by simpa⟩,rev_rev a⟩
  have hd : Disjoint (spokes S) ((spokes S).image rev) :=
    disjoint_left.mpr fun a ha hb => h a (mem_filter.mp ha).2 ((hrev a).mp hb)
  have he : incident S = spokes S ∪ (spokes S).image rev := by
    ext a
    rw [mem_union,hrev]; simp [spokes,incident]
  rw [he,card_union_of_disjoint hd,card_image_of_injective _ hi,spokes_card]
  omega

theorem halo_size (S : Finset (Site n)) : (halo S).card ≤ 5*S.card := by
  have h := card_union_le S ((spokes S).image dst)
  have hh : ((spokes S).image dst).card ≤ 4*S.card := card_image_le.trans_eq (spokes_card S)
  unfold halo; omega

theorem touch_iff : a ∈ incident S ↔ src a ∈ S ∨ dst a ∈ S := by simp [incident]

theorem halo_ends (ha : a ∈ incident S) : src a ∈ halo S ∧ dst a ∈ halo S := by
  rcases touch_iff.mp ha with h|h
  · exact ⟨mem_union_left _ h,mem_union_right _ (mem_image.mpr
      ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)⟩
  exact ⟨mem_union_right _ (mem_image.mpr
    ⟨rev a,mem_filter.mpr ⟨mem_univ _,by simpa⟩,dst_rev a⟩),mem_union_left _ h⟩

def live (S : Finset (Site n)) (m : ℕ) (a : Arc n) : Op m n :=
  if a ∈ incident S then 0 else hop m a
def reduced (S : Finset (Site n)) (m : ℕ) := ∑ a, live S m a

theorem reduced_sym (S : Finset (Site n)) (m : ℕ) : (reduced S m).IsSymm := by
  have h (a : Arc n) : Matrix.transpose (live S m a) = live S m (rev a) := by
    simp [live,touch_iff,or_comm,hop_transpose,apply_ite Matrix.transpose]
  unfold reduced
  rw [IsSymm,transpose_sum]
  simp only [h]
  exact sum_rev _

theorem reduced_nn (S : Finset (Site n)) (m : ℕ) : PositiveEntries (reduced S m) := by
  apply PositiveEntries.sum
  intro a _
  rw [live]
  split
  · exact fun _ _ => le_rfl
  exact hop_nn m a

theorem full_sum (m n : ℕ) : kinetic m n 1 = ∑ a : Arc n, hop m a := by rw [kinetic_eq,one_smul]
theorem full_sym (m n : ℕ) : (kinetic m n 1).IsSymm := gen_symm m (fun _ => rfl)

end QXY.Polar
