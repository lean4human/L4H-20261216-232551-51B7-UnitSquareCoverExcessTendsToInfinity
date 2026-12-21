import Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private theorem square_displacement_coordinate_bound (δ u v : ℝ)
    (radius : 0 ≤ δ) (distance : u ^ 2 + v ^ 2 ≤ δ ^ 2) :
    |u| ≤ δ ∧ |v| ≤ δ := by
  have component (r t : ℝ) (disk : r ^ 2 + t ^ 2 ≤ δ ^ 2) : |r| ≤ δ := by
    by_contra! bad
    have positive := mul_pos (sub_pos.mpr bad) (show 0 < |r| + δ by linarith)
    nlinarith [sq_abs r, sq_nonneg t]
  exact ⟨component u v distance, component v u (by linarith)⟩

private theorem closest_corner_coordinate (x : ℝ) :
    ∃ a : ℝ, (a = -(1 / 2) ∨ a = 1 / 2) ∧ (x - a) ^ 2 = (1 / 2 - |x|) ^ 2 := by
  by_cases nonnegative : 0 ≤ x
  · refine ⟨1 / 2, Or.inr rfl, ?_⟩
    rw [abs_of_nonneg nonnegative]
    ring
  · refine ⟨-(1 / 2), Or.inl rfl, ?_⟩
    rw [abs_of_neg (lt_of_not_ge nonnegative)]
    ring


theorem square_clearance_contains_inward_half_disk
    (δ x y : ℝ) (radius : 0 ≤ δ) (small : δ ≤ 1 / 2)
    (insideX : |x| ≤ 1 / 2) (insideY : |y| ≤ 1 / 2)
    (corners : ∀ a b : ℝ, (a = -(1 / 2) ∨ a = 1 / 2) →
      (b = -(1 / 2) ∨ b = 1 / 2) → 2 * δ ^ 2 ≤ (x - a) ^ 2 + (y - b) ^ 2) :
    ∃ p q : ℝ, (p = 1 ∧ q = 0 ∨ p = -1 ∧ q = 0 ∨ p = 0 ∧ q = 1 ∨ p = 0 ∧ q = -1) ∧
      ∀ u v : ℝ, u ^ 2 + v ^ 2 ≤ δ ^ 2 → 0 ≤ p * u + q * v →
        |x + u| ≤ 1 / 2 ∧ |y + v| ≤ 1 / 2 := by
  have safe : |x| ≤ 1 / 2 - δ ∨ |y| ≤ 1 / 2 - δ := by
    by_contra! bothNear
    obtain ⟨a, ha, ax⟩ := closest_corner_coordinate x
    obtain ⟨b, hb, byCoord⟩ := closest_corner_coordinate y
    have corner := corners a b ha hb
    rw [ax, byCoord] at corner
    have xShort : 1 / 2 - |x| < δ := by linarith [bothNear.1]
    have yShort : 1 / 2 - |y| < δ := by linarith [bothNear.2]
    have xPositive : 0 < δ + (1 / 2 - |x|) := by linarith
    have yPositive : 0 < δ + (1 / 2 - |y|) := by linarith
    nlinarith [mul_pos (sub_pos.mpr xShort) xPositive,
      mul_pos (sub_pos.mpr yShort) yPositive]
  have inward (z r : ℝ) (inside : |z| ≤ 1 / 2) (dr : |r| ≤ δ)
      (opposite : 0 ≤ z ∧ r ≤ 0 ∨ z ≤ 0 ∧ 0 ≤ r) : |z + r| ≤ 1 / 2 := by
    obtain ⟨zLow, zHigh⟩ := abs_le.mp inside
    obtain ⟨rLow, rHigh⟩ := abs_le.mp dr
    rcases opposite with ⟨zSign, rSign⟩ | ⟨zSign, rSign⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have away (z r : ℝ) (safe : |z| ≤ 1 / 2 - δ) (dr : |r| ≤ δ) :
      |z + r| ≤ 1 / 2 := (abs_add_le z r).trans (by linarith)
  rcases safe with safeX | safeY
  · by_cases yPositive : 0 ≤ y
    · refine ⟨0, -1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      intro u v distance half
      obtain ⟨du, dv⟩ := square_displacement_coordinate_bound δ u v radius distance
      exact ⟨away x u safeX du, inward y v insideY dv (Or.inl ⟨yPositive, by linarith⟩)⟩
    · refine ⟨0, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      intro u v distance half
      obtain ⟨du, dv⟩ := square_displacement_coordinate_bound δ u v radius distance
      exact ⟨away x u safeX du, inward y v insideY dv (Or.inr ⟨by linarith, by linarith⟩)⟩
  · by_cases xPositive : 0 ≤ x
    · refine ⟨-1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      intro u v distance half
      obtain ⟨du, dv⟩ := square_displacement_coordinate_bound δ u v radius distance
      exact ⟨inward x u insideX du (Or.inl ⟨xPositive, by linarith⟩), away y v safeY dv⟩
    · refine ⟨1, 0, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro u v distance half
      obtain ⟨du, dv⟩ := square_displacement_coordinate_bound δ u v radius distance
      exact ⟨inward x u insideX du (Or.inr ⟨by linarith, by linarith⟩), away y v safeY dv⟩

theorem rotated_square_clearance_contains_half_disk
    (a b c s x y δ : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (radius : 0 ≤ δ) (small : δ ≤ 1 / 2) (inside : insideUnit37327 a b c s x y)
    (corners : ∀ j k : ℝ, (j = -(1 / 2) ∨ j = 1 / 2) →
      (k = -(1 / 2) ∨ k = 1 / 2) →
        2 * δ ^ 2 ≤ (c * (x - a) + s * (y - b) - j) ^ 2 +
          (c * (y - b) - s * (x - a) - k) ^ 2) :
    ∃ p q : ℝ, (p = 1 ∧ q = 0 ∨ p = -1 ∧ q = 0 ∨ p = 0 ∧ q = 1 ∨ p = 0 ∧ q = -1) ∧
      ∀ u v : ℝ, u ^ 2 + v ^ 2 ≤ δ ^ 2 →
        0 ≤ p * (c * u + s * v) + q * (c * v - s * u) →
        insideUnit37327 a b c s (x + u) (y + v) := by
  obtain ⟨p, q, direction, contains⟩ :=
    square_clearance_contains_inward_half_disk δ _ _ radius small inside.1 inside.2 corners
  refine ⟨p, q, direction, ?_⟩
  intro u v distance half
  have rotatedDistance : (c * u + s * v) ^ 2 + (c * v - s * u) ^ 2 ≤ δ ^ 2 := by
    calc
      _ = (c ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2) := by ring
      _ = u ^ 2 + v ^ 2 := by rw [unit, one_mul]
      _ ≤ _ := distance
  have ⟨first, second⟩ := contains _ _ rotatedDistance half
  unfold insideUnit37327
  constructor
  · convert first using 2; ring
  · convert second using 2; ring


theorem square_corner_excludes_each_axis_half_disk
    (δ p q : ℝ) (positive : 0 < δ)
    (axis : p = 1 ∧ q = 0 ∨ p = -1 ∧ q = 0 ∨ p = 0 ∧ q = 1 ∨ p = 0 ∧ q = -1) :
    ∃ u v : ℝ, u ^ 2 + v ^ 2 ≤ δ ^ 2 ∧ 0 ≤ p * u + q * v ∧
      ¬ insideUnit37327 0 0 1 0 (1 / 2 + u) (1 / 2 + v) := by
  have outside : ¬ |(1 / 2 : ℝ) + δ| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  rcases axis with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨δ, 0, by simp, by simpa using positive.le, ?_⟩
    intro membership
    exact outside (by simpa [insideUnit37327] using membership.1)
  · refine ⟨0, δ, by simp, by simp, ?_⟩
    intro membership
    exact outside (by simpa [insideUnit37327] using membership.2)
  · refine ⟨0, δ, by simp, by simpa using positive.le, ?_⟩
    intro membership
    exact outside (by simpa [insideUnit37327] using membership.2)
  · refine ⟨δ, 0, by simp, by simp, ?_⟩
    intro membership
    exact outside (by simpa [insideUnit37327] using membership.1)
