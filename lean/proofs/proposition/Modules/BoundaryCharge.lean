import HalfDiskCharges
import SimplePathChargeCount
import Mathlib.Data.Fintype.Option

open MeasureTheory Set
open scoped ENNReal

def faceCoordinate (bottom : Bool) (p : ℝ × ℝ) : ℝ := if bottom then p.2 else p.1

def faceExterior (bottom : Bool) : Set (ℝ × ℝ) := {p | faceCoordinate bottom p < 0}

def closedFaceExterior (bottom : Bool) : Set (ℝ × ℝ) := {p | faceCoordinate bottom p ≤ 0}

def faceLine (bottom : Bool) : Set (ℝ × ℝ) := {p | faceCoordinate bottom p = 0}

private theorem vertical_face_line : faceLine false = ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) := by
  ext p
  simp [faceLine, faceCoordinate]

private theorem horizontal_face_line : faceLine true = ((univ : Set ℝ) ×ˢ {(0 : ℝ)}) := by
  ext p
  simp [faceLine, faceCoordinate]

private theorem face_line_measurable (bottom : Bool) : MeasurableSet (faceLine bottom) := by
  cases bottom
  · rw [vertical_face_line]
    exact (measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ
  · rw [horizontal_face_line]
    exact MeasurableSet.univ.prod (measurableSet_singleton (0 : ℝ))

private theorem face_line_null (bottom : Bool) : volume (faceLine bottom) = 0 := by
  cases bottom
  · rw [vertical_face_line]
    change (volume.prod volume) ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) = 0
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  · rw [horizontal_face_line]
    change (volume.prod volume) ((univ : Set ℝ) ×ˢ {(0 : ℝ)}) = 0
    rw [Measure.prod_prod, measure_singleton, mul_zero]

theorem closed_face_exterior_is_closed (bottom : Bool) : IsClosed (closedFaceExterior bottom) := by
  cases bottom
  · change IsClosed {p : ℝ × ℝ | p.1 ≤ 0}
    exact isClosed_le (by fun_prop) (by fun_prop)
  · change IsClosed {p : ℝ × ℝ | p.2 ≤ 0}
    exact isClosed_le (by fun_prop) (by fun_prop)

theorem tile_and_face_supply_overlap_charge
    (bottom : Bool) (a b c s δ : ℝ) (p : ℝ × ℝ)
    (unit : c ^ 2 + s ^ 2 = 1) (rNN : 0 ≤ δ) (small : δ ≤ 1 / 2)
    (inside : p ∈ coveringSquare a b c s) (onFace : p ∈ faceLine bottom)
    (clear : ∀ vertex : Bool × Bool, 2 * δ ^ 2 ≤ squaredPlaneDistance p (tileCorner a b c s vertex)) :
    ∃ charge : Set (ℝ × ℝ), MeasurableSet charge ∧
      charge ⊆ coveringSquare a b c s ∩ faceExterior bottom ∧
      charge ⊆ {q | squaredPlaneDistance p q ≤ δ ^ 2} ∧
      ENNReal.ofReal (δ ^ 2 * squareTilt c s / 2) ≤ volume charge := by
  obtain ⟨u,v,unitLeft,leftTilt,left⟩ :=
    tile_has_half_disk_at_clear_point a b c s δ p unit rNN small inside clear
  let f : ℝ := if bottom then 0 else -1
  let g : ℝ := if bottom then -1 else 0
  have unitRight : f ^ 2 + g ^ 2 = 1 := by cases bottom <;> norm_num [f,g]
  have tiltZero : squareTilt f g = 0 := by cases bottom <;> norm_num [squareTilt, f, g]
  let move := planeFrame p.1 p.2 1 0
  let overlap := move ⁻¹' halfDiskOverlap δ u v f g
  let charge := overlap \ faceLine bottom
  have volumeMove := plane_frame_preserves_volume p.1 p.2 1 0 (by norm_num)
  have measurable := measurable_half_disk_overlap δ u v f g
  have closer (q : ℝ × ℝ) (member : q ∈ charge) :
      squaredPlaneDistance p q ≤ δ ^ 2 ∧
      q ∈ coveringSquare a b c s ∧ q ∈ faceExterior bottom := by
    have hit : move q ∈ halfDiskOverlap δ u v f g := member.1
    obtain ⟨close, first, second⟩ := hit
    have translated : move q = (q.1 - p.1, q.2 - p.2) := by simp [move, planeFrame]
    rw [translated] at close first second
    have near : squaredPlaneDistance p q ≤ δ ^ 2 := by
      unfold squaredPlaneDistance
      nlinarith
    have exterior : q ∈ faceExterior bottom := by
      have offLine : q ∉ faceLine bottom := member.2
      cases bottom
      · change p.1 = 0 at onFace
        change q.1 ≠ 0 at offLine
        change q.1 < 0
        dsimp [f,g] at second
        linarith [lt_or_gt_of_ne offLine |>.resolve_right (by intro positive; linarith)]
      · change p.2 = 0 at onFace
        change q.2 ≠ 0 at offLine
        change q.2 < 0
        dsimp [f,g] at second
        linarith [lt_or_gt_of_ne offLine |>.resolve_right (by intro positive; linarith)]
    exact ⟨near, left q near first, exterior⟩
  refine ⟨charge, (measurable.preimage volumeMove.measurable).diff (face_line_measurable bottom),
    ?_, ?_, ?_⟩
  · intro q h
    exact (closer q h).2
  · exact fun q h => (closer q h).1
  · change _ ≤ volume (overlap \ faceLine bottom)
    rw [measure_sdiff_null (face_line_null bottom)]
    change _ ≤ volume (move ⁻¹' halfDiskOverlap δ u v f g)
    rw [volumeMove.measure_preimage measurable.nullMeasurableSet, ← leftTilt]
    have h := half_disk_area_pays_for_tilt_change δ u v f g rNN unitLeft unitRight
    rw [tiltZero, sub_zero, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))] at h
    exact h

theorem exterior_label_pointwise_loss
    {I : Type} [Fintype I] (tiles : I → Set (ℝ × ℝ)) (bottom : Bool) (L : ℝ)
    (length : ℕ) (label : ℕ → Option I) (simple : Set.InjOn label (Icc 0 length))
    (charge : Fin length → Set (ℝ × ℝ))
    (pair : ∀ j : Fin length,
      charge j ⊆ ((label j.val).elim (faceExterior bottom) tiles) ∩
        ((label (j.val + 1)).elim (faceExterior bottom) tiles)) (p : ℝ × ℝ) :
    coverageMultiplicity charge p ≤ excessDensity tiles (targetSquare L) p := by
  let extended : Option I → Set (ℝ × ℝ) := fun i => i.elim (faceExterior bottom) tiles
  have bound := path_charge_multiplicity_le_square_excess extended univ length label simple charge pair p
  have cnt : coverageMultiplicity extended p =
      regionIndicator (faceExterior bottom) p + coverageMultiplicity tiles p := by
    unfold coverageMultiplicity
    rw [Fintype.sum_option]
    rfl
  rw [excessDensity, cnt] at bound
  simp only [regionIndicator, Set.indicator_univ, Pi.one_apply] at bound
  rw [excessDensity]
  by_cases inTarget : p ∈ targetSquare L
  · have notOutside : p ∉ faceExterior bottom := by
      cases bottom
      · exact not_lt_of_ge inTarget.1.1
      · exact not_lt_of_ge inTarget.2.1
    simpa only [regionIndicator, Set.indicator_of_notMem notOutside, zero_add,
      Set.indicator_of_mem inTarget, Pi.one_apply] using bound
  · have exteriorLe : regionIndicator (faceExterior bottom) p ≤ 1 := by
      classical
      by_cases out : p ∈ faceExterior bottom <;> simp [regionIndicator, out]
    simp only [regionIndicator, Set.indicator_of_notMem inTarget, tsub_zero]
    apply bound.trans
    apply tsub_le_iff_right.mpr
    rw [add_comm (coverageMultiplicity tiles p)]
    exact add_le_add exteriorLe le_rfl
