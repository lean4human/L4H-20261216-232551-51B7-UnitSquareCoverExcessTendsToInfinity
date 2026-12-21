import CoverExcess
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal

def gridInterval {n : ℕ} (w padding : ℝ) (i : Fin n) : Set ℝ :=
  Icc ((i.val : ℝ) * w - padding) (((i.val : ℝ) + 1) * w + padding)

def squareGridCell {n : ℕ} (w padding : ℝ) (ij : Fin n × Fin n) : Set (ℝ × ℝ) :=
  gridInterval w padding ij.1 ×ˢ gridInterval w padding ij.2

private theorem grid_index_for_coordinate (n : ℕ) (positiveN : 0 < n)
    (w x : ℝ) (positiveW : 0 < w) (lo : 0 ≤ x) (hi : x ≤ n * w) :
    ∃ i : Fin n, x ∈ gridInterval w 0 i := by
  let f := ⌊x / w⌋₊
  have floorLo : (f : ℝ) ≤ x / w := Nat.floor_le (div_nonneg lo positiveW.le)
  have floorHi : x / w < (f : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases before : f < n
  · refine ⟨⟨f, before⟩, ?_⟩
    change (f : ℝ) * w - 0 ≤ x ∧ x ≤ ((f : ℝ) + 1) * w + 0
    simp only [sub_zero, add_zero]
    exact ⟨(le_div_iff₀ positiveW).mp floorLo, (div_lt_iff₀ positiveW).mp floorHi |>.le⟩
  · have finite : n - 1 < n := by omega
    refine ⟨⟨n - 1, finite⟩, ?_⟩
    change ((n - 1 : ℕ) : ℝ) * w - 0 ≤ x ∧ x ≤ (((n - 1 : ℕ) : ℝ) + 1) * w + 0
    have difference : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      exact_mod_cast (show n - 1 + 1 = n by omega)
    have lesser : ((n - 1 : ℕ) : ℝ) ≤ f := by exact_mod_cast (show n - 1 ≤ f by omega)
    simp only [sub_zero, add_zero, difference]
    exact ⟨(le_div_iff₀ positiveW).mp (lesser.trans floorLo), hi⟩

theorem square_grid_covers_target (n : ℕ) (positiveN : 0 < n) (w : ℝ) (positiveW : 0 < w) :
    targetSquare ((n : ℝ) * w) ⊆ ⋃ ij : Fin n × Fin n, squareGridCell w 0 ij := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨i, hi⟩ := grid_index_for_coordinate n positiveN w x positiveW hx.1 hx.2
  obtain ⟨j, hj⟩ := grid_index_for_coordinate n positiveN w y positiveW hy.1 hy.2
  exact mem_iUnion.mpr ⟨(i, j), hi, hj⟩

private noncomputable def nearIntervals (n : ℕ) (w x : ℝ) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun i => x ∈ gridInterval w 3 i

private theorem near_intervals_count (n : ℕ) (w : ℝ) (low : 1 ≤ w) (high : w ≤ 2)
    (x : ℝ) : (nearIntervals n w x).card ≤ 9 := by
  classical
  let indices := nearIntervals n w x
  by_cases empty : indices = ∅
  · simp [← show indices = nearIntervals n w x by rfl, empty]
  · have nonempty : indices.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    let j := indices.min' nonempty
    have jMember : j ∈ indices := Finset.min'_mem _ _
    have upperX : x ≤ ((j.val : ℝ) + 1) * w + 3 := (Finset.mem_filter.mp jMember).2.2
    have lesser (i : Fin n) (member : i ∈ indices) : j.val ≤ i.val :=
      Finset.min'_le indices i member
    have width (i : Fin n) (member : i ∈ indices) : i.val - j.val < 9 := by
      have lowerX : (i.val : ℝ) * w - 3 ≤ x := (Finset.mem_filter.mp member).2.1
      have gap : ((i.val : ℝ) - j.val) * w ≤ 8 := by nlinarith
      have realLesser : (j.val : ℝ) ≤ i.val := by exact_mod_cast lesser i member
      have mul := mul_le_mul_of_nonneg_right low (sub_nonneg.mpr realLesser)
      have realGap : (i.val : ℝ) - j.val ≤ 8 := by nlinarith
      rw [← Nat.cast_sub (lesser i member)] at realGap
      exact Nat.lt_succ_of_le (by exact_mod_cast realGap)
    have card : indices.card ≤ (Finset.range 9).card := by
      apply Finset.card_le_card_of_injOn (fun i => i.val - j.val)
      · intro i member
        exact Finset.mem_range.mpr (width i member)
      · intro i memberI k memberK equal
        change i.val - j.val = k.val - j.val at equal
        exact Fin.ext (by have ilo := lesser i memberI; have klo := lesser k memberK; omega)
    simpa [indices] using card

theorem grid_expansion_multiplicity (n : ℕ) (w : ℝ) (low : 1 ≤ w) (high : w ≤ 2)
    (p : ℝ × ℝ) : coverageMultiplicity (fun ij : Fin n × Fin n => squareGridCell w 3 ij) p ≤ 81 := by
  classical
  have selected : (Finset.univ.filter fun ij : Fin n × Fin n => p ∈ squareGridCell w 3 ij) =
      (nearIntervals n w p.1).product (nearIntervals n w p.2) := by
    ext ⟨i,j⟩
    simp [nearIntervals, squareGridCell]
  unfold coverageMultiplicity regionIndicator
  simp only [Set.indicator_apply, Pi.one_apply]
  rw [← Finset.sum_filter, selected, Finset.sum_const, nsmul_one]
  change (((nearIntervals n w p.1) ×ˢ (nearIntervals n w p.2)).card : ℝ≥0∞) ≤ 81
  rw [Finset.card_product]
  exact_mod_cast Nat.mul_le_mul (near_intervals_count n w low high p.1)
    (near_intervals_count n w low high p.2)

theorem square_grid_expansion_total (n : ℕ) (w : ℝ) (low : 1 ≤ w) (high : w ≤ 2)
    (area : Measure (ℝ × ℝ)) :
    ∑ ij : Fin n × Fin n, area (squareGridCell w 3 ij) ≤ 81 * area univ := by
  have measurable (ij : Fin n × Fin n) : MeasurableSet (squareGridCell w 3 ij) :=
    measurableSet_Icc.prod measurableSet_Icc
  calc
    _ = ∫⁻ p, coverageMultiplicity (fun ij : Fin n × Fin n => squareGridCell w 3 ij) p ∂area := by
      unfold coverageMultiplicity
      have indicator (ij : Fin n × Fin n) : Measurable (regionIndicator (squareGridCell w 3 ij)) :=
        measurable_const.indicator (measurable ij)
      rw [lintegral_finsetSum Finset.univ (fun i _ => indicator i)]
      exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (measurable i)).symm
    _ ≤ ∫⁻ _, (81 : ℝ≥0∞) ∂area := lintegral_mono (grid_expansion_multiplicity n w low high)
    _ = _ := lintegral_const _
