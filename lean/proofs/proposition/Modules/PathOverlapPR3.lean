import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

namespace SquareCover

def pathVertices (n : ℕ) (hits : ℕ → Prop) [DecidablePred hits] : Finset ℕ :=
  (Finset.range n).filter hits

def pathEdges (n : ℕ) (hits : ℕ → Prop) [DecidablePred hits] : Finset ℕ :=
  (Finset.range (n - 1)).filter fun i => hits i ∧ hits (i+1)

theorem path_overlap_count (n : ℕ) (hits : ℕ → Prop) [DecidablePred hits] :
    (pathEdges n hits).card ≤ (pathVertices n hits).card - 1 := by
  let vertices := pathVertices n hits
  let edges := pathEdges n hits
  have nextVertex (i : ℕ) (member : i ∈ edges) : i+1 ∈ vertices := by
    obtain ⟨beforeEnd, _, next⟩ := Finset.mem_filter.mp member
    have index := Finset.mem_range.mp beforeEnd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), next⟩
  by_cases inhabited : vertices.Nonempty
  · let first := vertices.min' inhabited
    let targets := edges.image (fun i => i+1)
    have subset : targets ⊆ vertices.erase first := by
      intro j inTargets
      obtain ⟨i, member, rfl⟩ := Finset.mem_image.mp inTargets
      have leftVertex : i ∈ vertices := by
        obtain ⟨beforeEnd, left, _⟩ := Finset.mem_filter.mp member
        have index := Finset.mem_range.mp beforeEnd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), left⟩
      have minBound : first ≤ i := Finset.min'_le vertices _ leftVertex
      exact Finset.mem_erase.mpr ⟨by omega, nextVertex i member⟩
    have sameCount : targets.card = edges.card := by
      apply Finset.card_image_of_injective
      intro i j eq
      exact Nat.succ.inj eq
    have firstMember : first ∈ vertices := Finset.min'_mem _ _
    calc
      edges.card = targets.card := sameCount.symm
      _ ≤ (vertices.erase first).card := Finset.card_le_card subset
      _ = vertices.card - 1 := Finset.card_erase_of_mem firstMember
  · have edgeEmpty : edges = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      exact fun ⟨i, member⟩ => inhabited ⟨i+1, nextVertex i member⟩
    change edges.card ≤ vertices.card - 1
    rw [edgeEmpty]
    exact Nat.zero_le _

end SquareCover
