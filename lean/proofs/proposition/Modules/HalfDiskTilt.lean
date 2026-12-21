import HalfDiskSectorArea
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory
open scoped ENNReal

noncomputable def squareTilt (a b : ℝ) : ℝ := min |a| |b|

private theorem abs_diff_abs_le_of_abs_sum_le (a c β : ℝ) (bound : |a + c| ≤ β) :
    |(|a| - |c|)| ≤ β := by
  have first : |a| ≤ |a + c| + |c| := by
    simpa only [add_assoc, add_neg_cancel, add_zero, abs_neg] using abs_add_le (a + c) (-c)
  have second : |c| ≤ |a + c| + |a| := by
    have triangle := abs_add_le (c + a) (-a)
    rw [add_assoc, add_neg_cancel, add_zero, add_comm c a, abs_neg] at triangle
    exact triangle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem min_diff_le {a b c d β : ℝ} (ac : a - c ≤ β) (bd : b - d ≤ β) :
    min a b - min c d ≤ β := by
  rcases le_total c d with h | h
  · rw [min_eq_left h]
    linarith [min_le_left a b]
  · rw [min_eq_right h]
    linarith [min_le_right a b]

theorem square_tilt_difference_le_aperture (a b c d : ℝ)
    (first : a ^ 2 + b ^ 2 = 1) (second : c ^ 2 + d ^ 2 = 1) :
    |squareTilt a b - squareTilt c d| ≤ Real.arccos (-(a * c + b * d)) := by
  let dot := a * c + b * d
  let β := Real.arccos (-dot)
  have dotLow : -1 ≤ dot := by unfold dot; nlinarith [sq_nonneg (a + c), sq_nonneg (b + d)]
  have dotHigh : dot ≤ 1 := by unfold dot; nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  have radius : 0 ≤ β := Real.arccos_nonneg _
  have upper : β ≤ Real.pi := Real.arccos_le_pi _
  have cosine : Real.cos β = -dot := Real.cos_arccos (by linarith) (by linarith)
  have chord : (a + c) ^ 2 + (b + d) ^ 2 = (2 * Real.sin (β / 2)) ^ 2 := by
    have twice : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
      simpa only [show 2 * (β / 2) = β by ring] using Real.cos_two_mul (β / 2)
    have identity := Real.sin_sq_add_cos_sq (β / 2)
    unfold dot at cosine
    nlinarith
  have sinNN : 0 ≤ Real.sin (β / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have sinLe := Real.sin_le (show 0 ≤ β / 2 by linarith)
  have coordinate (x : ℝ) (sqBound : x ^ 2 ≤ (2 * Real.sin (β / 2)) ^ 2) : |x| ≤ β :=
    (sq_le_sq.mp sqBound).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
  have xBound : |a + c| ≤ β := coordinate _ (by linarith [chord, sq_nonneg (b + d)])
  have yBound : |b + d| ≤ β := coordinate _ (by linarith [chord, sq_nonneg (a + c)])
  have xDiff := abs_le.mp (abs_diff_abs_le_of_abs_sum_le a c β xBound)
  have yDiff := abs_le.mp (abs_diff_abs_le_of_abs_sum_le b d β yBound)
  unfold squareTilt
  have reverse : min |c| |d| - min |a| |b| ≤ β :=
    min_diff_le (by linarith [xDiff.1]) (by linarith [yDiff.1])
  exact abs_le.mpr ⟨by linarith, min_diff_le xDiff.2 yDiff.2⟩

theorem half_disk_area_pays_for_tilt_change (R a b c d : ℝ)
    (radius : 0 ≤ R) (first : a ^ 2 + b ^ 2 = 1) (second : c ^ 2 + d ^ 2 = 1) :
    ENNReal.ofReal (R ^ 2 * |squareTilt a b - squareTilt c d| / 2) ≤
      volume (halfDiskOverlap R a b c d) := by
  apply le_trans _ (half_disk_overlap_area R a b c d radius first second)
  apply ENNReal.ofReal_le_ofReal
  have bound := mul_le_mul_of_nonneg_left
    (square_tilt_difference_le_aperture a b c d first second) (sq_nonneg R)
  linarith
