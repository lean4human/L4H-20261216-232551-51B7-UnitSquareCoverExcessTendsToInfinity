import SquareCoverEnergyBound
import VerticalGridCapacity
import Mathlib.Algebra.Order.Floor.Semiring

open MeasureTheory Set

private theorem recip_excess_bound {major minor : ℝ}
    (minorNN : 0 ≤ minor) (ordered : minor ≤ major) (unit : major ^ 2 + minor ^ 2 = 1) :
    1 / major - 1 ≤ 2 * minor ^ 2 := by
  have majorNN := minorNN.trans ordered
  have minorSq := pow_le_pow_left₀ minorNN ordered 2
  have half : 1 / 2 ≤ major := by
    by_contra! bad
    have small := mul_pos (sub_pos.mpr bad) (show 0 < 1 / 2 + major by linarith)
    nlinarith
  have positive : 0 < major := by linarith
  have atMostOne : major ≤ 1 := by
    have bound : major ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg minor]
    have absBound := sq_le_sq.mp bound
    simpa [abs_of_nonneg majorNN] using absBound
  have subtract : 1 - major ≤ minor ^ 2 := by
    nlinarith [mul_nonneg majorNN (sub_nonneg.mpr atMostOne)]
  have scale : minor ^ 2 ≤ (2 * minor ^ 2) * major := by
    nlinarith [mul_nonneg (sq_nonneg minor) (show 0 ≤ 2 * major - 1 by linarith)]
  have ratio : (1 - major) / major ≤ 2 * minor ^ 2 :=
    (div_le_iff₀ positive).2 (subtract.trans scale)
  rwa [sub_div, div_self positive.ne'] at ratio

theorem secant_excess_le_two_tilt_squared {c s : ℝ} (unit : c ^ 2 + s ^ 2 = 1) :
    1 / max |c| |s| - 1 ≤ 2 * (squareTilt c s) ^ 2 := by
  unfold squareTilt
  rcases le_total |s| |c| with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact recip_excess_bound (abs_nonneg s) h (by simpa only [sq_abs] using unit)
  · rw [max_eq_right h, min_eq_left h]
    exact recip_excess_bound (abs_nonneg c) h (by simpa only [sq_abs, add_comm] using unit)

def localSquareCoverTiltEstimate (C : ℝ) : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (w : ℝ), 1 < w → w ≤ 2 →
    ∀ (a b c s : Fin m → ℝ), cover37327 m ((n : ℝ) * w) a b c s →
      let tile := fun i : Fin m => coveringSquare (a i) (b i) (c i) (s i)
      let excess := excessMeasure volume tile (targetSquare ((n : ℝ) * w))
      let hit := fun (j : Fin n × Fin n) i => (tile i ∩ squareGridCell w 0 j).Nonempty
      let tilt := fun i : Fin m => squareTilt (c i) (s i)
      let cost := fun (j : Fin n × Fin n) => C * (excess (squareGridCell w 3 j)).toReal
      (∀ j i, hit (⟨0, hn⟩, j) i → tilt i ≤ cost (⟨0, hn⟩, j)) ∧
      (∀ j i, hit (j, ⟨0, hn⟩) i → tilt i ≤ cost (j, ⟨0, hn⟩)) ∧
      ∀ j i k, hit j i → hit j k → |tilt i - tilt k| ≤ cost j
