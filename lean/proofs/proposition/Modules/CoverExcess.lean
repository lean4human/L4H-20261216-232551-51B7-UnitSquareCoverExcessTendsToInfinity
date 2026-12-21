import CoverArea
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Set
open scoped ENNReal

noncomputable def regionIndicator {X : Type} (region : Set X) : X → ℝ≥0∞ :=
  region.indicator 1

noncomputable def coverageMultiplicity {X I : Type} [Fintype I]
    (tiles : I → Set X) (p : X) : ℝ≥0∞ :=
  ∑ i, regionIndicator (tiles i) p

noncomputable def excessDensity {X I : Type} [Fintype I]
    (tiles : I → Set X) (region : Set X) (p : X) : ℝ≥0∞ :=
  coverageMultiplicity tiles p - regionIndicator region p

noncomputable def excessMeasure {X I : Type} [Fintype I] [MeasurableSpace X]
    (area : Measure X) (tiles : I → Set X) (region : Set X) : Measure X :=
  area.withDensity (excessDensity tiles region)

theorem region_indicator_le_multiplicity {X I : Type} [Fintype I]
    (tiles : I → Set X) (region : Set X) (coverage : region ⊆ ⋃ i, tiles i) (p : X) :
    regionIndicator region p ≤ coverageMultiplicity tiles p := by
  classical
  by_cases covered : p ∈ region
  · obtain ⟨i, tile⟩ := mem_iUnion.mp (coverage covered)
    have term : regionIndicator (tiles i) p ≤ ∑ j, regionIndicator (tiles j) p :=
      Finset.single_le_sum (f := fun j : I => regionIndicator (tiles j) p)
        (fun _ _ => bot_le) (Finset.mem_univ i)
    simpa [regionIndicator, coverageMultiplicity, covered, tile] using term
  · simp [regionIndicator, covered]

theorem excess_measure_add_region {X I : Type} [Fintype I] [MeasurableSpace X]
    (area : Measure X) (tiles : I → Set X) (region window : Set X)
    (measTiles : ∀ i, MeasurableSet (tiles i)) (measRegion : MeasurableSet region)
    (measWindow : MeasurableSet window) (coverage : region ⊆ ⋃ i, tiles i) :
    excessMeasure area tiles region window + area (window ∩ region) =
      ∑ i, area (window ∩ tiles i) := by
  classical
  have measurableIndicator (s : Set X) (hs : MeasurableSet s) : Measurable (regionIndicator s) :=
    measurable_const.indicator hs
  have integrate (s : Set X) (hs : MeasurableSet s) :
      (∫⁻ p in window, regionIndicator s p ∂area) = area (window ∩ s) := by
    rw [regionIndicator, lintegral_indicator_one hs, Measure.restrict_apply hs, inter_comm]
  have density : (fun p => regionIndicator region p + excessDensity tiles region p) =
      coverageMultiplicity tiles := by
    funext p
    rw [excessDensity, add_comm, tsub_add_cancel_of_le
      (region_indicator_le_multiplicity tiles region coverage p)]
  rw [excessMeasure, withDensity_apply _ measWindow, ← integrate region measRegion, add_comm,
    ← lintegral_add_left (measurableIndicator region measRegion), density]
  unfold coverageMultiplicity
  rw [lintegral_finsetSum Finset.univ (fun i _ => measurableIndicator (tiles i) (measTiles i))]
  exact Finset.sum_congr rfl fun i _ => integrate (tiles i) (measTiles i)

theorem square_cover_excess_volume (m : ℕ) (L : ℝ) (nonnegative : 0 ≤ L)
    (a b c s : Fin m → ℝ) (cover : cover37327 m L a b c s) :
    excessMeasure volume (fun i => coveringSquare (a i) (b i) (c i) (s i)) (targetSquare L) univ =
      ENNReal.ofReal ((m : ℝ) - L ^ 2) := by
  let tiles := fun i : Fin m => coveringSquare (a i) (b i) (c i) (s i)
  have coverage : targetSquare L ⊆ ⋃ i, tiles i := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨i, inside⟩ := cover.2 x y hx.1 hx.2 hy.1 hy.2
    exact mem_iUnion.mpr ⟨i, inside⟩
  have localIdentity := excess_measure_add_region volume tiles (targetSquare L) univ
    (fun i => measurableSet_coveringSquare _ _ _ _) (measurableSet_Icc.prod measurableSet_Icc)
    MeasurableSet.univ coverage
  simp only [univ_inter, target_square_volume L nonnegative] at localIdentity
  have unit (i : Fin m) : volume (tiles i) = 1 :=
    unit_covering_square_volume _ _ _ _ (cover.1 i)
  simp only [unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at localIdentity
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_natCast]
  exact (ENNReal.eq_sub_of_add_eq (by finiteness) localIdentity)
