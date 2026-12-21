import CenterMargin
import ClearSegments
import HalfDiskCharges
import Mathlib.Analysis.Convex.Topology

open Set MeasureTheory

theorem tile_center_in_expanded_cell
    {n : ℕ} (w : ℝ) (ij : Fin n × Fin n) (a b c s : ℝ)
    (unit : c ^ 2 + s ^ 2 = 1)
    (touch : (coveringSquare a b c s ∩ squareGridCell w 0 ij).Nonempty) :
    (a, b) ∈ squareGridCell w 1 ij := by
  obtain ⟨⟨x,y⟩, inTile, hx, hy⟩ := touch
  have inside : insideUnit37327 a b c s x y := inTile
  have bound := tile_point_distance_squared_to_center a b c s x y unit inside
  have xClose : |x - a| ≤ 1 := by
    have h : (x - a) ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith [sq_nonneg (y - b)]
    simpa using sq_le_sq.mp h
  have yClose : |y - b| ≤ 1 := by
    have h : (y - b) ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith [sq_nonneg (x - a)]
    simpa using sq_le_sq.mp h
  have xl : (ij.1.val : ℝ) * w ≤ x := by simpa [gridInterval] using hx.1
  have xu : x ≤ ((ij.1.val : ℝ) + 1) * w := by simpa [gridInterval] using hx.2
  have yl : (ij.2.val : ℝ) * w ≤ y := by simpa [gridInterval] using hy.1
  have yu : y ≤ ((ij.2.val : ℝ) + 1) * w := by simpa [gridInterval] using hy.2
  have xBounds := abs_le.mp xClose
  have yBounds := abs_le.mp yClose
  change ((ij.1.val : ℝ) * w - 1 ≤ a ∧ a ≤ ((ij.1.val : ℝ) + 1) * w + 1) ∧
    ((ij.2.val : ℝ) * w - 1 ≤ b ∧ b ≤ ((ij.2.val : ℝ) + 1) * w + 1)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem translated_segment_connected (a b c s length offset : ℝ) :
    IsPreconnected ((fun t => planeFramePoint a b c s t offset) '' Icc 0 length) := by
  apply (convex_Icc (0 : ℝ) length).isPreconnected.image
  unfold planeFramePoint
  fun_prop

private theorem interval_interpolate {l u x y fraction : ℝ}
    (first : x ∈ Icc l u) (last : y ∈ Icc l u) (low : 0 ≤ fraction) (high : fraction ≤ 1) :
    (1 - fraction) * x + fraction * y ∈ Icc l u := by
  constructor
  · have h := mul_le_mul_of_nonneg_left first.1 (sub_nonneg.mpr high)
    have k := mul_le_mul_of_nonneg_left last.1 low
    linarith
  · have h := mul_le_mul_of_nonneg_left first.2 (sub_nonneg.mpr high)
    have k := mul_le_mul_of_nonneg_left last.2 low
    linarith

theorem square_offsets_in_centered_target
    (L a b a' b' c s length : ℝ) (unit : c ^ 2 + s ^ 2 = 1) (positive : 0 < length)
    (shiftX : a + c * length = a') (shiftY : b + s * length = b')
    (firstX : a ∈ Icc (3 / 8) (L - 3 / 8)) (firstY : b ∈ Icc (3 / 8) (L - 3 / 8))
    (lastX : a' ∈ Icc (3 / 8) (L - 3 / 8)) (lastY : b' ∈ Icc (3 / 8) (L - 3 / 8))
    (t offset : ℝ) (onLine : t ∈ Icc 0 length) (small : |offset| ≤ 3 / 8) :
    planeFramePoint a b c s t offset ∈ targetSquare L := by
  let fraction := t / length
  have fraction0 : 0 ≤ fraction := div_nonneg onLine.1 positive.le
  have fraction1 : fraction ≤ 1 := (div_le_iff₀ positive).mpr (by simpa using onLine.2)
  have lt : fraction * length = t := div_mul_cancel₀ t positive.ne'
  have xLine : a + c * t = (1 - fraction) * a + fraction * a' := by
    rw [← shiftX]
    rw [← lt]
    ring
  have yLine : b + s * t = (1 - fraction) * b + fraction * b' := by
    rw [← shiftY]
    rw [← lt]
    ring
  have x := interval_interpolate firstX lastX fraction0 fraction1
  have y := interval_interpolate firstY lastY fraction0 fraction1
  rw [← xLine] at x
  rw [← yLine] at y
  have hc : |c| ≤ 1 := by
    have h : c ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg s]
    simpa using sq_le_sq.mp h
  have hs : |s| ≤ 1 := by
    have h : s ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg c]
    simpa using sq_le_sq.mp h
  have dx : |s * offset| ≤ 3 / 8 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hs small (abs_nonneg offset) (by norm_num : (0 : ℝ) ≤ 1)
  have dy : |c * offset| ≤ 3 / 8 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul hc small (abs_nonneg offset) (by norm_num : (0 : ℝ) ≤ 1)
  have xShift := abs_le.mp dx
  have yShift := abs_le.mp dy
  change (0 ≤ a + c * t - s * offset ∧ a + c * t - s * offset ≤ L) ∧
    (0 ≤ b + s * t + c * offset ∧ b + s * t + c * offset ≤ L)
  exact ⟨⟨by linarith [x.1], by linarith [x.2]⟩, ⟨by linarith [y.1], by linarith [y.2]⟩⟩
