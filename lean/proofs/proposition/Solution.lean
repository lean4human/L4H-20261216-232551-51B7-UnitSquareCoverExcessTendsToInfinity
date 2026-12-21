import Target
import CoverResolutionReduction
import CentersLocalTilt
import BoundaryLocalTilt

open MeasureTheory Set

theorem frozen_cover_target_of_local_tilt (C : ℝ) (nonnegative : 0 ≤ C)
    (localEstimate : localSquareCoverTiltEstimate C) : wishpool_target_prop := by
  intro K
  let threshold : ℝ := (K : ℝ) + 2 * (4 * (81 * C * (K : ℝ)) ^ 2 + (K : ℝ))
  refine ⟨⌈threshold⌉₊ + 1, ?_⟩
  intro n hn m hm possible
  obtain ⟨L, sideLarge, a, b, c, s, cover⟩ := possible
  have nPos : 0 < n := by omega
  have nPosR : 0 < (n : ℝ) := by exact_mod_cast nPos
  have oneN : 1 ≤ (n : ℝ) := by exact_mod_cast nPos
  have area := area_bound_of_cover m L (nPosR.le.trans sideLarge.le) a b c s cover
  have budget : (m : ℝ) ≤ (n : ℝ) ^ 2 + (K : ℝ) := by exact_mod_cast hm
  have thresholdLe : threshold ≤ (n : ℝ) :=
    (Nat.le_ceil threshold).trans (by exact_mod_cast (show ⌈threshold⌉₊ ≤ n by omega))
  have thresholdK : (K : ℝ) ≤ threshold := by
    dsimp [threshold]
    linarith [sq_nonneg (81 * C * (K : ℝ)), show 0 ≤ (K : ℝ) by positivity]
  by_cases long : 2 * (n : ℝ) < L
  · have longSq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 * n by positivity) long.le 2
    have nSquare : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith [mul_nonneg nPosR.le (sub_nonneg.mpr oneN)]
    linarith [thresholdK.trans thresholdLe]
  let w := L / (n : ℝ)
  have size : (n : ℝ) * w = L := by
    unfold w
    field_simp
  have spacing : 1 < w := (lt_div_iff₀ nPosR).2 (by simpa using sideLarge)
  have wHigh : w ≤ 2 := (div_le_iff₀ nPosR).2 (by linarith)
  rw [← size] at cover
  obtain ⟨left, bottom, between⟩ := localEstimate n m nPos w spacing wHigh a b c s cover
  have energy :=
    square_cover_energy_from_local_excess n m nPos w spacing.le wHigh a b c s cover
      C nonnegative left bottom between
  rw [size] at energy
  have cap := cover_vertical_grid_capacity n m w spacing a b c s cover
  rw [size] at cap
  let loss : ℝ := (m : ℝ) - L ^ 2
  have lossNN : 0 ≤ loss := sub_nonneg.mpr area
  have Lsquare : (n : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ nPosR.le sideLarge.le 2
  have lossLe : loss ≤ (K : ℝ) := by dsimp [loss]; linarith
  have energyAtK : (∑ i, (squareTilt (c i) (s i)) ^ 2) ≤
      4 * (81 * C * (K : ℝ)) ^ 2 + (K : ℝ) := by
    have costs := mul_le_mul_of_nonneg_left lossLe (show 0 ≤ 81 * C by positivity)
    have costsPow := pow_le_pow_left₀ (show 0 ≤ 81 * C * loss by positivity) costs 2
    exact energy.trans (by dsimp [loss] at *; linarith)
  have capSum : (∑ i, 1 / max |c i| |s i|) ≤
      (m : ℝ) + 2 * ∑ i, (squareTilt (c i) (s i)) ^ 2 := by
    have count : (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
    rw [Finset.mul_sum, count, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      have h := secant_excess_le_two_tilt_squared (cover.1 i)
      linarith
  have clear : ((n : ℝ) + 1) * (n : ℝ) < ((n : ℝ) + 1) * L :=
    mul_lt_mul_of_pos_left sideLarge (by positivity)
  dsimp [threshold] at thresholdLe
  linarith

theorem square_cover_local_tilt_estimate : localSquareCoverTiltEstimate 6000 := by
  intro n m hn w wLow wHigh a b c s cover
  dsimp only
  have LNN : 0 ≤ (n : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro j i touches
    exact boundary_cell_tilt_bound n m hn w ((n : ℝ) * w) wHigh LNN
      false j a b c s cover i touches
  · intro j i touches
    exact boundary_cell_tilt_bound n m hn w ((n : ℝ) * w) wHigh LNN
      true j a b c s cover i touches
  · intro j i k hitI hitK
    exact same_cell_tilt_difference_bound n m w ((n : ℝ) * w) wHigh LNN
      j a b c s cover i k hitI hitK

theorem wishpool_solution : wishpool_target_prop :=
  frozen_cover_target_of_local_tilt 6000 (by norm_num) square_cover_local_tilt_estimate
