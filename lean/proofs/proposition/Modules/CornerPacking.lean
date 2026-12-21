import CoverExcess
import TileCornerSectors
import Mathlib.Basic.ENNReal.BigOperators

open Set MeasureTheory
open scoped ENNReal

theorem packed_corner_sectors_pay_for_selected_vertices
    {I : Type} [Fintype I] (a b c s : I → ℝ)
    (unit : ∀ i, c i ^ 2 + s i ^ 2 = 1)
    (target window rectangle : Set (ℝ × ℝ))
    (targetMeas : MeasurableSet target) (windowMeas : MeasurableSet window)
    (rectMeas : MeasurableSet rectangle)
    (covered : target ⊆ ⋃ i, coveringSquare (a i) (b i) (c i) (s i))
    (selected : Finset (I × (Bool × Bool)))
    (contained : ∀ label ∈ selected,
      tileCornerSector (a label.1) (b label.1) (c label.1) (s label.1) label.2 ⊆ rectangle ∩ window) :
    ENNReal.ofReal ((selected.card : ℝ) * (Real.pi / 16)) ≤ volume rectangle +
      excessMeasure volume (fun i => coveringSquare (a i) (b i) (c i) (s i)) target window := by
  classical
  let tiles := fun i : I => coveringSquare (a i) (b i) (c i) (s i)
  let sectors := fun label : I × (Bool × Bool) =>
    tileCornerSector (a label.1) (b label.1) (c label.1) (s label.1) label.2
  let chosen := fun i : I => Finset.univ.filter fun corner => (i, corner) ∈ selected
  have byTile (i : I) : (∑ corner ∈ chosen i, volume (sectors (i, corner))) ≤
      volume ((rectangle ∩ window) ∩ tiles i) := by
    have disjoint : (↑(chosen i) : Set (Bool × Bool)).PairwiseDisjoint
        (fun corner => sectors (i, corner)) := by
      intro corner _ other _ diff
      exact two_corner_sectors_disjoint _ _ _ _ corner other diff
    have sectorMeasurable : ∀ corner ∈ chosen i, MeasurableSet (sectors (i, corner)) := by
      intro corner _
      exact measurable_tile_corner_sector _ _ _ _ (unit i) corner
    rw [← measure_biUnion_finset disjoint sectorMeasurable]
    apply measure_mono
    intro p inUnion
    obtain ⟨corner, inChosen, inSector⟩ := mem_iUnion₂.mp inUnion
    have inSelection : (i, corner) ∈ selected := (Finset.mem_filter.mp inChosen).2
    exact ⟨contained _ inSelection inSector,
      tile_corner_sector_in_tile _ _ _ _ corner inSector⟩
  have selectAll : selected = Finset.univ.filter (fun i => i ∈ selected) := by
    ext label
    simp
  have grouped : (∑ label ∈ selected, volume (sectors label)) =
      ∑ i, ∑ corner ∈ chosen i, volume (sectors (i, corner)) := by
    conv_lhs => rw [selectAll, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [chosen, Finset.sum_filter]
  have mass := excess_measure_add_region volume tiles target (rectangle ∩ window)
    (fun i => measurableSet_coveringSquare _ _ _ _) targetMeas (rectMeas.inter windowMeas) covered
  calc
    _ = ∑ _label ∈ selected, ENNReal.ofReal (Real.pi / 16) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg selected.card), ENNReal.ofReal_natCast,
        Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ label ∈ selected, volume (sectors label) := by
      apply Finset.sum_le_sum
      intro label _
      exact tile_corner_sector_area _ _ _ _ (unit label.1) label.2
    _ = _ := grouped
    _ ≤ ∑ i, volume ((rectangle ∩ window) ∩ tiles i) := Finset.sum_le_sum fun i _ => byTile i
    _ = _ := mass.symm
    _ ≤ _ := by
      rw [add_comm (volume rectangle)]
      apply add_le_add
      · exact measure_mono inter_subset_right
      · exact measure_mono (inter_subset_left.trans inter_subset_left)
