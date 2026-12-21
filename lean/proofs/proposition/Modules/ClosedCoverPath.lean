import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Connected.Basic

open Set

def closedCoverIntersectionGraph {X I : Type} (segment : Set X) (tiles : I → Set X) : SimpleGraph I where
  Adj i j := i ≠ j ∧ (segment ∩ (tiles i ∩ tiles j)).Nonempty
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, by simpa only [inter_comm (tiles i) (tiles j)] using h.2⟩
  loopless := by
    constructor
    intro i h
    exact h.1 rfl

theorem closed_cover_supplies_simple_path {X I : Type} [TopologicalSpace X] [Finite I]
    (segment : Set X) (connected : IsPreconnected segment) (tiles : I → Set X)
    (closed : ∀ i, IsClosed (tiles i)) (covered : segment ⊆ ⋃ i, tiles i)
    (first last : I) (meetsFirst : (segment ∩ tiles first).Nonempty)
    (meetsLast : (segment ∩ tiles last).Nonempty) :
    ∃ path : (closedCoverIntersectionGraph segment tiles).Walk first last, path.IsPath := by
  classical
  let graph := closedCoverIntersectionGraph segment tiles
  suffices reach : graph.Reachable first last from reach.exists_isPath
  by_contra unreachable
  let nearby := ⋃ i : {i // graph.Reachable first i}, tiles i.1
  let distant := ⋃ i : {i // ¬ graph.Reachable first i}, tiles i.1
  have closedNear : IsClosed nearby := isClosed_iUnion_of_finite fun i => closed i.1
  have closedFar : IsClosed distant := isClosed_iUnion_of_finite fun i => closed i.1
  have coveredBySplit : segment ⊆ nearby ∪ distant := by
    intro p hp
    obtain ⟨i, inTile⟩ := mem_iUnion.mp (covered hp)
    by_cases reach : graph.Reachable first i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i, reach⟩, inTile⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, reach⟩, inTile⟩)
  have hasNear : (segment ∩ nearby).Nonempty := by
    obtain ⟨p, hs, hf⟩ := meetsFirst
    exact ⟨p, hs, mem_iUnion.mpr ⟨⟨first, SimpleGraph.Reachable.rfl⟩, hf⟩⟩
  have hasFar : (segment ∩ distant).Nonempty := by
    obtain ⟨p, hs, hf⟩ := meetsLast
    exact ⟨p, hs, mem_iUnion.mpr ⟨⟨last, unreachable⟩, hf⟩⟩
  obtain ⟨p, hs, fromNear, fromFar⟩ := (isPreconnected_closed_iff.mp connected)
    nearby distant closedNear closedFar coveredBySplit hasNear hasFar
  obtain ⟨i, hi⟩ := mem_iUnion.mp fromNear
  obtain ⟨j, hj⟩ := mem_iUnion.mp fromFar
  have different : i.1 ≠ j.1 := by
    intro same
    exact j.2 (same ▸ i.2)
  have adjacent : graph.Adj i.1 j.1 := ⟨different, ⟨p, hs, hi, hj⟩⟩
  exact j.2 (i.2.trans adjacent.reachable)
