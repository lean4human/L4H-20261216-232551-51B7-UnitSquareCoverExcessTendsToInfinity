import CoverExcess
import PathOverlapPR3

open Set MeasureTheory
open scoped ENNReal

open Classical in
private theorem multiplicity_eq_number_of_labels {X I : Type} [Fintype I]
    (regions : I → Set X) (p : X) :
    coverageMultiplicity regions p = ((Finset.univ.filter fun j => p ∈ regions j).card : ℝ≥0∞) := by
  classical
  unfold coverageMultiplicity regionIndicator
  simp only [Set.indicator_apply, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_one]

theorem path_charge_multiplicity_le_square_excess {X I : Type} [Fintype I]
    (tiles : I → Set X) (target : Set X) (length : ℕ)
    (label : ℕ → I) (simple : Set.InjOn label (Icc 0 length))
    (charge : Fin length → Set X)
    (pair : ∀ j : Fin length, charge j ⊆ tiles (label j.val) ∩ tiles (label (j.val + 1)))
    (p : X) : coverageMultiplicity charge p ≤ excessDensity tiles target p := by
  classical
  let hits := fun j : ℕ => p ∈ tiles (label j)
  let tileLabels := Finset.univ.filter fun i : I => p ∈ tiles i
  let chargeLabels := Finset.univ.filter fun i : Fin length => p ∈ charge i
  have pathLabels : (SquareCover.pathVertices (length + 1) hits).card ≤ tileLabels.card := by
    apply Finset.card_le_card_of_injOn label
    · intro k member
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp member).2⟩
    · intro k kMem j jMem eq
      have kBound := Finset.mem_range.mp (Finset.mem_filter.mp kMem).1
      have jBound := Finset.mem_range.mp (Finset.mem_filter.mp jMem).1
      exact simple ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩ eq
  have chargeEdges : chargeLabels.card ≤ (SquareCover.pathEdges (length + 1) hits).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro j member
      have atCharge := (Finset.mem_filter.mp member).2
      have pairMember := pair j atCharge
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have h := j.isLt; omega), pairMember⟩
    · intro j _ k _ eq
      exact Fin.ext eq
  have total := chargeEdges.trans (SquareCover.path_overlap_count (length + 1) hits)
  have numeric : chargeLabels.card ≤ tileLabels.card - 1 := by omega
  rw [multiplicity_eq_number_of_labels, excessDensity, multiplicity_eq_number_of_labels]
  change (chargeLabels.card : ℝ≥0∞) ≤ (tileLabels.card : ℝ≥0∞) - regionIndicator target p
  by_cases inside : p ∈ target
  · simp only [regionIndicator, Set.indicator_of_mem inside, Pi.one_apply]
    have cast := (show (chargeLabels.card : ℝ≥0∞) ≤ ((tileLabels.card - 1 : ℕ) : ℝ≥0∞) by
      exact_mod_cast numeric)
    simpa only [ENNReal.natCast_sub, Nat.cast_one] using cast
  · simp only [regionIndicator, Set.indicator_of_notMem inside, tsub_zero]
    exact_mod_cast (show chargeLabels.card ≤ tileLabels.card by omega)
