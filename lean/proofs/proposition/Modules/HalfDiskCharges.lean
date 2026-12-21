import CoverArea
import HalfDiskClearance
import HalfDiskTilt
import PlaneFrame
import TileCornerSectors

open Set MeasureTheory
open scoped ENNReal

def squaredPlaneDistance (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private theorem unit_normal_of_axis (c s u v : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (axis : u = 1 ∧ v = 0 ∨ u = -1 ∧ v = 0 ∨ u = 0 ∧ v = 1 ∨ u = 0 ∧ v = -1) :
    (u * c - v * s) ^ 2 + (u * s + v * c) ^ 2 = 1 ∧
      squareTilt (u * c - v * s) (u * s + v * c) = squareTilt c s := by
  rcases axis with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [unit, squareTilt, min_comm, add_comm]

theorem tile_has_half_disk_at_clear_point (a b c s δ : ℝ) (p : ℝ × ℝ)
    (unit : c ^ 2 + s ^ 2 = 1) (rNN : 0 ≤ δ) (small : δ ≤ 1 / 2)
    (inside : p ∈ coveringSquare a b c s)
    (clear : ∀ vertex : Bool × Bool,
      2 * δ ^ 2 ≤ squaredPlaneDistance p (tileCorner a b c s vertex)) :
    ∃ nx ny : ℝ, nx ^ 2 + ny ^ 2 = 1 ∧ squareTilt nx ny = squareTilt c s ∧
      ∀ q : ℝ × ℝ, squaredPlaneDistance p q ≤ δ ^ 2 →
        0 ≤ nx * (q.1 - p.1) + ny * (q.2 - p.2) →
        q ∈ coveringSquare a b c s := by
  have localClear (x y : ℝ) (xSide : x = -(1 / 2) ∨ x = 1 / 2)
      (ySide : y = -(1 / 2) ∨ y = 1 / 2) :
      2 * δ ^ 2 ≤ ((planeFrame a b c s p).1 - x) ^ 2 +
        ((planeFrame a b c s p).2 - y) ^ 2 := by
    have vertexClear (vertex : Bool × Bool)
        (same : tileCorner a b c s vertex = planeFramePoint a b c s x y) :
        2 * δ ^ 2 ≤ ((planeFrame a b c s p).1 - x) ^ 2 +
          ((planeFrame a b c s p).2 - y) ^ 2 := by
      have physical := clear vertex
      rw [same] at physical
      have equality := plane_frame_squared_distance a b c s unit p (planeFramePoint a b c s x y)
      rw [plane_frame_point_coordinates a b c s unit] at equality
      rw [equality]
      exact physical
    rcases xSide with rfl | rfl <;> rcases ySide with rfl | rfl
    · exact vertexClear (false, false) (by simp [tile_corner_eq_frame_point])
    · exact vertexClear (false, true) (by simp [tile_corner_eq_frame_point])
    · exact vertexClear (true, false) (by simp [tile_corner_eq_frame_point])
    · exact vertexClear (true, true) (by simp [tile_corner_eq_frame_point])
  obtain ⟨u,v,axis,contained⟩ :=
    rotated_square_clearance_contains_half_disk a b c s p.1 p.2 δ unit rNN small inside localClear
  obtain ⟨normalized, tilt⟩ := unit_normal_of_axis c s u v unit axis
  refine ⟨u * c - v * s, u * s + v * c, normalized, tilt, ?_⟩
  intro q distance half
  have actualDistance : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ δ ^ 2 := by
    unfold squaredPlaneDistance at distance
    nlinarith
  have normal : 0 ≤ u * (c * (q.1 - p.1) + s * (q.2 - p.2)) +
      v * (c * (q.2 - p.2) - s * (q.1 - p.1)) := by
    convert half using 1; ring
  have fit := contained _ _ actualDistance normal
  change insideUnit37327 a b c s q.1 q.2
  rw [show p.1 + (q.1 - p.1) = q.1 by ring,
    show p.2 + (q.2 - p.2) = q.2 by ring] at fit
  exact fit

theorem measurable_half_disk_overlap (R a b c d : ℝ) : MeasurableSet (halfDiskOverlap R a b c d) := by
  apply IsClosed.measurableSet
  change IsClosed ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} ∩
    ({p : ℝ × ℝ | 0 ≤ a * p.1 + b * p.2} ∩ {p : ℝ × ℝ | 0 ≤ c * p.1 + d * p.2}))
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

theorem tile_pair_supplies_overlap_charge
    (a b c s a' b' c' s' δ : ℝ) (p : ℝ × ℝ)
    (firstUnit : c ^ 2 + s ^ 2 = 1) (secondUnit : c' ^ 2 + s' ^ 2 = 1)
    (rNN : 0 ≤ δ) (small : δ ≤ 1 / 2)
    (first : p ∈ coveringSquare a b c s) (second : p ∈ coveringSquare a' b' c' s')
    (firstClear : ∀ vertex : Bool × Bool, 2 * δ ^ 2 ≤ squaredPlaneDistance p (tileCorner a b c s vertex))
    (secondClear : ∀ vertex : Bool × Bool, 2 * δ ^ 2 ≤ squaredPlaneDistance p (tileCorner a' b' c' s' vertex)) :
    ∃ charge : Set (ℝ × ℝ), MeasurableSet charge ∧
      charge ⊆ coveringSquare a b c s ∩ coveringSquare a' b' c' s' ∧
      charge ⊆ {q | squaredPlaneDistance p q ≤ δ ^ 2} ∧
      ENNReal.ofReal (δ ^ 2 * |squareTilt c s - squareTilt c' s'| / 2) ≤ volume charge := by
  obtain ⟨u,v,unitLeft,leftTilt,left⟩ :=
    tile_has_half_disk_at_clear_point a b c s δ p firstUnit rNN small first firstClear
  obtain ⟨u',v',unitRight,rightTilt,right⟩ :=
    tile_has_half_disk_at_clear_point a' b' c' s' δ p secondUnit rNN small second secondClear
  let move := planeFrame p.1 p.2 1 0
  let charge := move ⁻¹' halfDiskOverlap δ u v u' v'
  have movePreserving := plane_frame_preserves_volume p.1 p.2 1 0 (by norm_num)
  have measurable := measurable_half_disk_overlap δ u v u' v'
  have inside (q : ℝ × ℝ) (h : q ∈ charge) :
      squaredPlaneDistance p q ≤ δ ^ 2 ∧
        0 ≤ u * (q.1 - p.1) + v * (q.2 - p.2) ∧
        0 ≤ u' * (q.1 - p.1) + v' * (q.2 - p.2) := by
    change move q ∈ halfDiskOverlap δ u v u' v' at h
    obtain ⟨close, left, right⟩ := h
    have translated : move q = (q.1 - p.1, q.2 - p.2) := by simp [move, planeFrame]
    rw [translated] at close left right
    refine ⟨?_, left, right⟩
    unfold squaredPlaneDistance
    nlinarith
  refine ⟨charge, measurable.preimage movePreserving.measurable, ?_, ?_, ?_⟩
  · intro q h
    obtain ⟨close, fit1, fit2⟩ := inside q h
    exact ⟨left q close fit1, right q close fit2⟩
  · exact fun q h => (inside q h).1
  · change _ ≤ volume (move ⁻¹' halfDiskOverlap δ u v u' v')
    rw [movePreserving.measure_preimage measurable.nullMeasurableSet, ← leftTilt, ← rightTilt]
    exact half_disk_area_pays_for_tilt_change δ u v u' v' rNN unitLeft unitRight
