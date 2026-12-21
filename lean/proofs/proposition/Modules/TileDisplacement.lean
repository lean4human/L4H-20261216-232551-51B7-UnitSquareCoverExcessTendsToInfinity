import Target
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem normal_coordinates_preserve_square_distance (c s x y : ℝ)
    (unit : c ^ 2 + s ^ 2 = 1) :
    (c * x + s * y) ^ 2 + (c * y - s * x) ^ 2 = x ^ 2 + y ^ 2 := by
  calc
    _ = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = _ := by rw [unit, one_mul]

theorem tile_contains_centered_half_unit_disk
    (a b c s x y : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (radius : (x - a) ^ 2 + (y - b) ^ 2 ≤ 1 / 4) : insideUnit37327 a b c s x y := by
  have norm := normal_coordinates_preserve_square_distance c s (x - a) (y - b) unit
  constructor
  · have first : (c * (x - a) + s * (y - b)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      linarith [sq_nonneg (c * (y - b) - s * (x - a))]
    simpa using sq_le_sq.mp first
  · have second : (c * (y - b) - s * (x - a)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      linarith [sq_nonneg (c * (x - a) + s * (y - b))]
    simpa using sq_le_sq.mp second

theorem tile_point_distance_squared_to_center
    (a b c s x y : ℝ) (unit : c ^ 2 + s ^ 2 = 1) (inside : insideUnit37327 a b c s x y) :
    (x - a) ^ 2 + (y - b) ^ 2 ≤ 1 / 2 := by
  have norm := normal_coordinates_preserve_square_distance c s (x - a) (y - b) unit
  have first := sq_le_sq.mpr (show |c * (x - a) + s * (y - b)| ≤ |(1 / 2 : ℝ)| by simpa using inside.1)
  have second := sq_le_sq.mpr (show |c * (y - b) - s * (x - a)| ≤ |(1 / 2 : ℝ)| by simpa using inside.2)
  linarith

theorem tile_horizontal_width_at_most_two (a b c s x y x' y' : ℝ)
    (unit : c ^ 2 + s ^ 2 = 1)
    (first : insideUnit37327 a b c s x y) (second : insideUnit37327 a b c s x' y') :
    |x' - x| ≤ 2 := by
  have distance {u v : ℝ} (inside : insideUnit37327 a b c s u v) : |u - a| ≤ 1 := by
    have bound := tile_point_distance_squared_to_center a b c s u v unit inside
    have sq : (u - a) ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith [sq_nonneg (v - b)]
    simpa using sq_le_sq.mp sq
  have difference := abs_sub (x' - a) (x - a)
  rw [show x' - a - (x - a) = x' - x by ring] at difference
  exact difference.trans (by linarith [distance first, distance second])
