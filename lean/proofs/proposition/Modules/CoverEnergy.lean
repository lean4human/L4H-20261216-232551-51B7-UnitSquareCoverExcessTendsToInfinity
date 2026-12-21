import CoverExcess
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Set
open scoped ENNReal

noncomputable def weightedCoverage {X I : Type} [Fintype I]
    (regions : I → Set X) (weights : I → ℝ≥0∞) (p : X) : ℝ≥0∞ :=
  ∑ i, weights i * regionIndicator (regions i) p

private theorem weighted_coverage_measurable {X I : Type} [Fintype I] [MeasurableSpace X]
    (regions : I → Set X) (weights : I → ℝ≥0∞) (regionsMeasurable : ∀ i, Measurable (regionIndicator (regions i))) :
    Measurable (weightedCoverage regions weights) := by
  unfold weightedCoverage
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (regionsMeasurable i))

private theorem integral_weighted_coverage {X I : Type} [Fintype I] [MeasurableSpace X]
    (area : Measure X) (regions : I → Set X) (weights : I → ℝ≥0∞)
    (regionsMeasurable : ∀ i, MeasurableSet (regions i)) :
    ∫⁻ p, weightedCoverage regions weights p ∂area = ∑ i, weights i * area (regions i) := by
  have integrand (i : I) : Measurable (regionIndicator (regions i)) :=
    measurable_const.indicator (regionsMeasurable i)
  unfold weightedCoverage
  have weightMeasurable (i : I) : Measurable (fun p => weights i * regionIndicator (regions i) p) :=
    measurable_const.mul (integrand i)
  rw [lintegral_finsetSum Finset.univ (fun i _ => weightMeasurable i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [lintegral_const_mul _ (integrand i), regionIndicator, lintegral_indicator_one (regionsMeasurable i)]

theorem weighted_cover_density_le {X I J : Type} [Fintype I] [Fintype J]
    (tiles : I → Set X) (cells : J → Set X) (weights : I → ℝ≥0∞)
    (bounds : J → ℝ≥0∞) (region : Set X) (p : X)
    (unitBound : ∀ i, weights i ≤ 1)
    (covered : p ∈ region → ∃ i, p ∈ tiles i)
    (hasCell : p ∈ region → ∃ j, p ∈ cells j)
    (localBound : ∀ i j, p ∈ tiles i → p ∈ cells j → weights i ≤ bounds j) :
    weightedCoverage tiles weights p ≤ weightedCoverage cells bounds p + excessDensity tiles region p := by
  classical
  have term (i : I) : weights i * regionIndicator (tiles i) p ≤ regionIndicator (tiles i) p := by
    conv_rhs => rw [← one_mul (regionIndicator (tiles i) p)]
    gcongr
    exact unitBound i
  by_cases inRegion : p ∈ region
  · obtain ⟨i, inTile⟩ := covered inRegion
    obtain ⟨j, inCell⟩ := hasCell inRegion
    let remaining := ∑ l ∈ Finset.univ.erase i, regionIndicator (tiles l) p
    have restCover : remaining + 1 = coverageMultiplicity tiles p := by
      simpa [remaining, coverageMultiplicity, regionIndicator, inTile] using
        Finset.sum_erase_add Finset.univ (fun l => regionIndicator (tiles l) p) (Finset.mem_univ i)
    have restExcess : remaining = excessDensity tiles region p := by
      simpa [excessDensity, regionIndicator, inRegion] using
        ENNReal.eq_sub_of_add_eq (by simp : (1 : ℝ≥0∞) ≠ ⊤) restCover
    have weightedRest : (∑ l ∈ Finset.univ.erase i, weights l * regionIndicator (tiles l) p) +
        weights i = weightedCoverage tiles weights p := by
      simpa [weightedCoverage, regionIndicator, inTile] using Finset.sum_erase_add Finset.univ
        (fun l => weights l * regionIndicator (tiles l) p) (Finset.mem_univ i)
    have cellTotal : bounds j ≤ weightedCoverage cells bounds p := by
      simpa [weightedCoverage, regionIndicator, inCell] using
        Finset.single_le_sum (f := fun l : J => bounds l * regionIndicator (cells l) p)
          (fun _ _ => bot_le) (Finset.mem_univ j)
    rw [← weightedRest, add_comm, ← restExcess]
    exact add_le_add ((localBound i j inTile inCell).trans cellTotal)
      (Finset.sum_le_sum (fun l _ => term l))
  · simp only [excessDensity, regionIndicator, indicator_of_notMem inRegion, tsub_zero]
    exact (Finset.sum_le_sum fun i _ => term i).trans (le_add_self)

theorem weighted_cover_energy_le {X I J : Type} [Fintype I] [Fintype J] [MeasurableSpace X]
    (area : Measure X) (tiles : I → Set X) (cells : J → Set X)
    (weights : I → ℝ≥0∞) (bounds : J → ℝ≥0∞) (region : Set X)
    (tilesMeasurable : ∀ i, MeasurableSet (tiles i)) (cellsMeasurable : ∀ j, MeasurableSet (cells j))
    (tileArea : ∀ i, area (tiles i) = 1) (unitBound : ∀ i, weights i ≤ 1)
    (covered : region ⊆ ⋃ i, tiles i) (hasCell : region ⊆ ⋃ j, cells j)
    (localBound : ∀ i j p, p ∈ tiles i → p ∈ cells j → weights i ≤ bounds j) :
    ∑ i, weights i ≤ (∑ j, bounds j * area (cells j)) + excessMeasure area tiles region univ := by
  have left : ∫⁻ p, weightedCoverage tiles weights p ∂area = ∑ i, weights i := by
    rw [integral_weighted_coverage area tiles weights tilesMeasurable]
    simp [tileArea]
  rw [← left, ← integral_weighted_coverage area cells bounds cellsMeasurable]
  rw [excessMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_add_left (weighted_coverage_measurable cells bounds
      (fun j => measurable_const.indicator (cellsMeasurable j)))]
  apply lintegral_mono
  intro p
  exact weighted_cover_density_le tiles cells weights bounds region p unitBound
    (fun pg => mem_iUnion.mp (covered pg)) (fun pg => mem_iUnion.mp (hasCell pg))
    (fun i j => localBound i j p)
