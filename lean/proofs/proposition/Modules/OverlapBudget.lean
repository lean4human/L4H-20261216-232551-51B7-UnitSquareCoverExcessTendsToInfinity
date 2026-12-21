import CoverExcess
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal

theorem overlap_charges_le_local_excess {X I J : Type} [MeasurableSpace X] [Fintype I] [Fintype J]
    (area : Measure X) (tiles : I → Set X) (region window : Set X) (charged : J → Set X)
    (measWindow : MeasurableSet window) (measCharged : ∀ j, MeasurableSet (charged j))
    (inside : ∀ j, charged j ⊆ window)
    (pointwise : ∀ p ∈ window, coverageMultiplicity charged p ≤ excessDensity tiles region p) :
    ∑ j, area (charged j) ≤ excessMeasure area tiles region window := by
  have measurable (j : J) : Measurable (regionIndicator (charged j)) :=
    measurable_const.indicator (measCharged j)
  calc
    _ = ∫⁻ p in window, coverageMultiplicity charged p ∂area := by
      unfold coverageMultiplicity
      rw [lintegral_finsetSum Finset.univ (fun j _ => measurable j)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [regionIndicator, lintegral_indicator_one (measCharged j),
        Measure.restrict_apply (measCharged j), inter_eq_left.mpr (inside j)]
    _ ≤ ∫⁻ p in window, excessDensity tiles region p ∂area := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measWindow] with p member
      exact pointwise p member
    _ = _ := (withDensity_apply _ measWindow).symm

theorem tilt_change_le_total_path_variation (tilt : ℕ → ℝ) (length : ℕ) :
    |tilt length - tilt 0| ≤ ∑ j ∈ Finset.range length, |tilt (j + 1) - tilt j| := by
  induction length with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      _ = |(tilt n - tilt 0) + (tilt (n + 1) - tilt n)| := by congr 1; ring
      _ ≤ |tilt n - tilt 0| + |tilt (n + 1) - tilt n| := abs_add_le _ _
      _ ≤ _ := add_le_add ih le_rfl

theorem real_budget_from_fifty_segments (d e : ℝ) (nn : 0 ≤ d)
    (charged : 50 * (1 / 384 : ℝ) ^ 2 / 2 * d ≤ e) : d ≤ 6000 * e := by
  linarith
