import BoundaryCharge
import StripPathLocalTilt

open Set MeasureTheory
open scoped ENNReal

private theorem cover_offset_bound (j : Fin 97) : |squareCoverOffset j| ≤ 3 / 8 := by
  have upper : (j.val : ℝ) ≤ 96 := by exact_mod_cast (show j.val ≤ 96 by omega)
  unfold squareCoverOffset
  exact abs_le.mpr ⟨by linarith [show 0 ≤ (j.val : ℝ) by positivity], by linarith⟩

theorem boundary_cell_tilt_bound
    (n m : ℕ) (nPos : 0 < n) (w L : ℝ) (wHigh : w ≤ 2) (LNN : 0 ≤ L)
    (bottom : Bool) (j : Fin n) (a b c s : Fin m → ℝ) (cover : cover37327 m L a b c s)
    (i : Fin m) :
    let ij : Fin n × Fin n := if bottom then (j, ⟨0, nPos⟩) else (⟨0, nPos⟩, j)
    let tiles := fun k : Fin m => coveringSquare (a k) (b k) (c k) (s k)
    let loss := excessMeasure volume tiles (targetSquare L) (squareGridCell w 3 ij)
    (tiles i ∩ squareGridCell w 0 ij).Nonempty →
    squareTilt (c i) (s i) ≤ 6000 * loss.toReal := by
  dsimp only
  intro touches
  let ij : Fin n × Fin n := if bottom then (j, ⟨0, nPos⟩) else (⟨0, nPos⟩, j)
  let tiles := fun k : Fin m => coveringSquare (a k) (b k) (c k) (s k)
  let loss := excessMeasure volume tiles (targetSquare L) (squareGridCell w 3 ij)
  change squareTilt (c i) (s i) ≤ 6000 * loss.toReal
  have tiltNN (k : Fin m) : 0 ≤ squareTilt (c k) (s k) := le_min (abs_nonneg _) (abs_nonneg _)
  by_cases small : loss < ENNReal.ofReal (1 / 100)
  · have margin := small_cell_excess_forces_center_margin n m w L ij a b c s i
      (cover.1 i) touches small
    have center := tile_center_in_expanded_cell w ij (a i) (b i) (c i) (s i) (cover.1 i) touches
    let e : ℝ := if bottom then 0 else -1
    let f : ℝ := if bottom then -1 else 0
    let length := faceCoordinate bottom (a i, b i)
    have unit : e ^ 2 + f ^ 2 = 1 := by cases bottom <;> norm_num [e,f]
    have positive : 0 < length := by
      cases bottom <;> simp [length, faceCoordinate] <;> linarith [margin.1, margin.2.2.1]
    have upper : length ≤ 17 / 4 := by
      cases bottom
      · have h : a i ≤ 1 * w + 1 := by simpa [ij, gridInterval] using center.1.2
        simpa [length, faceCoordinate] using (show a i ≤ 17 / 4 by linarith)
      · have h : b i ≤ 1 * w + 1 := by simpa [ij, gridInterval] using center.2.2
        simpa [length, faceCoordinate] using (show b i ≤ 17 / 4 by linarith)
    let point (k : Fin 97) (t : ℝ) := planeFramePoint (a i) (b i) e f t (squareCoverOffset k)
    have hGeometry (k : Fin 97) (t : ℝ) (range : t ∈ Icc 0 length) :
        point k t ∈ squareGridCell w 2 ij ∧ point k t ∈ targetSquare L := by
      have offset := abs_le.mp (cover_offset_bound k)
      have hx : (ij.1.val : ℝ) * w - 1 ≤ a i ∧ a i ≤ ((ij.1.val : ℝ) + 1) * w + 1 := center.1
      have hy : (ij.2.val : ℝ) * w - 1 ≤ b i ∧ b i ≤ ((ij.2.val : ℝ) + 1) * w + 1 := center.2
      cases bottom
      · have tBound : 0 ≤ t ∧ t ≤ a i := range
        have xBound : 0 ≤ a i - t ∧ a i - t ≤ w + 2 := ⟨by linarith [tBound.2],
          by simp [ij] at hx; linarith [hx.2, tBound.1]⟩
        have yBound : (j.val : ℝ) * w - 2 ≤ b i - squareCoverOffset k ∧
            b i - squareCoverOffset k ≤ ((j.val : ℝ) + 1) * w + 2 := by
          simp [ij] at hy
          exact ⟨by linarith [hy.1, offset.2], by linarith [hy.2, offset.1]⟩
        have targetX : a i - t ∈ Icc 0 L := ⟨xBound.1, by linarith [margin.2.1, tBound.1]⟩
        have targetY : b i - squareCoverOffset k ∈ Icc 0 L :=
          ⟨by linarith [margin.2.2.1, offset.2], by linarith [margin.2.2.2, offset.1]⟩
        have windowX : a i - t ∈ Icc (-2) (w + 2) := ⟨by linarith [xBound.1], xBound.2⟩
        simp [point, planeFramePoint, e, f, ij, squareGridCell, gridInterval, targetSquare]
        exact ⟨⟨⟨by linarith [windowX.1], by linarith [yBound.1]⟩,
          by linarith [windowX.2], by linarith [yBound.2]⟩,
          ⟨by linarith [targetX.1], by linarith [targetY.1]⟩,
          by linarith [targetX.2], by linarith [targetY.2]⟩
      · have tBound : 0 ≤ t ∧ t ≤ b i := range
        have yBound : 0 ≤ b i - t ∧ b i - t ≤ w + 2 := ⟨by linarith [tBound.2],
          by simp [ij] at hy; linarith [hy.2, tBound.1]⟩
        have xBound : (j.val : ℝ) * w - 2 ≤ a i + squareCoverOffset k ∧
            a i + squareCoverOffset k ≤ ((j.val : ℝ) + 1) * w + 2 := by
          simp [ij] at hx
          exact ⟨by linarith [hx.1, offset.1], by linarith [hx.2, offset.2]⟩
        have targetY : b i - t ∈ Icc 0 L := ⟨yBound.1, by linarith [margin.2.2.2, tBound.1]⟩
        have targetX : a i + squareCoverOffset k ∈ Icc 0 L :=
          ⟨by linarith [margin.1, offset.1], by linarith [margin.2.1, offset.2]⟩
        have windowY : b i - t ∈ Icc (-2) (w + 2) := ⟨by linarith [yBound.1], yBound.2⟩
        simp [point, planeFramePoint, e, f, ij, squareGridCell, gridInterval, targetSquare]
        exact ⟨⟨⟨by linarith [xBound.1], by linarith [windowY.1]⟩,
          by linarith [xBound.2], by linarith [windowY.2]⟩,
          ⟨by linarith [targetX.1], by linarith [targetY.1]⟩,
          by linarith [targetX.2], by linarith [targetY.2]⟩
    let labelSets (k : Option (Fin m)) := k.elim (closedFaceExterior bottom) tiles
    let chargedSets (k : Option (Fin m)) := k.elim (faceExterior bottom) tiles
    let tilt (k : Option (Fin m)) : ℝ := k.elim 0 (fun y => squareTilt (c y) (s y))
    have closedLabels (k : Option (Fin m)) : IsClosed (labelSets k) := by
      cases k with
      | none => exact closed_face_exterior_is_closed bottom
      | some k =>
        change IsClosed ({p : ℝ × ℝ | |c k * (p.1 - a k) + s k * (p.2 - b k)| ≤ 1 / 2} ∩
          {p : ℝ × ℝ | |c k * (p.2 - b k) - s k * (p.1 - a k)| ≤ 1 / 2})
        exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
    have beginning (k : Fin 97) : point k 0 ∈ labelSets (some i) := by
      have sq : (squareCoverOffset k) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := sq_le_sq.mpr (by
        simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)] using cover_offset_bound k)
      apply tile_contains_centered_half_unit_disk _ _ _ _ _ _ (cover.1 i)
      cases bottom <;> simp [point, planeFramePoint, e, f] <;> linarith
    have ending (k : Fin 97) : point k length ∈ labelSets none := by
      cases bottom <;> simp [point, planeFramePoint, length, e, f, labelSets, closedFaceExterior, faceCoordinate]
    have covered (k : Fin 97) (t : ℝ) (ht : t ∈ Icc 0 length) :
        ∃ l : Option (Fin m), point k t ∈ labelSets l := by
      have atTarget := (hGeometry k t ht).2
      obtain ⟨l, h⟩ := cover.2 (point k t).1 (point k t).2 atTarget.1.1 atTarget.1.2 atTarget.2.1 atTarget.2.2
      exact ⟨some l, h⟩
    have facePoint (k : Fin 97) (t : ℝ) (ht : t ∈ Icc 0 length)
        (face : point k t ∈ labelSets none) : point k t ∈ faceLine bottom := by
      have inside := (hGeometry k t ht).2
      cases bottom
      · exact le_antisymm (show (point k t).1 ≤ 0 from face) inside.1.1
      · exact le_antisymm (show (point k t).2 ≤ 0 from face) inside.2.1
    have available (u v : Option (Fin m)) (different : u ≠ v) (k : Fin 97) (t : ℝ)
        (ht : t ∈ Icc 0 length) (hitU : point k t ∈ labelSets u) (hitV : point k t ∈ labelSets v)
        (clear : ∀ tile : Fin m, ∀ vertex : Bool × Bool,
          2 * (1 / 384 : ℝ) ^ 2 ≤ squaredPlaneDistance (point k t)
            (tileCorner (a tile) (b tile) (c tile) (s tile) vertex)) :
        ∃ charge : Set (ℝ × ℝ), MeasurableSet charge ∧
          charge ⊆ chargedSets u ∩ chargedSets v ∧
          charge ⊆ {q | squaredPlaneDistance (point k t) q ≤ (1 / 384 : ℝ) ^ 2} ∧
          ENNReal.ofReal ((1 / 384 : ℝ) ^ 2 * |tilt u - tilt v| / 2) ≤ volume charge := by
      cases u with
      | none =>
        cases v with
        | none => exact (different rfl).elim
        | some v =>
          obtain ⟨charge, measurable, subset, close, mass⟩ := tile_and_face_supply_overlap_charge
            bottom (a v) (b v) (c v) (s v) (1 / 384) (point k t) (cover.1 v) (by norm_num)
            (by norm_num) hitV (facePoint k t ht hitU) (clear v)
          exact ⟨charge, measurable, by simpa [chargedSets, inter_comm] using subset, close,
            by simpa [tilt, abs_of_nonneg (tiltNN v)] using mass⟩
      | some u =>
        cases v with
        | none =>
          obtain ⟨charge, measurable, subset, close, mass⟩ := tile_and_face_supply_overlap_charge
            bottom (a u) (b u) (c u) (s u) (1 / 384) (point k t) (cover.1 u) (by norm_num)
            (by norm_num) hitU (facePoint k t ht hitV) (clear u)
          exact ⟨charge, measurable, subset, close, by simpa [tilt, abs_of_nonneg (tiltNN u)] using mass⟩
        | some v =>
          exact tile_pair_supplies_overlap_charge (a u) (b u) (c u) (s u) (a v) (b v) (c v) (s v)
            (1 / 384) (point k t) (cover.1 u) (cover.1 v) (by norm_num) (by norm_num)
            hitU hitV (clear u) (clear v)
    have result := clear_strips_control_path_tilt n m w L ij a b c s cover
      (a i) (b i) e f length unit positive.le upper (some i) none labelSets chargedSets tilt closedLabels
      (fun k t h => (hGeometry k t h).1) covered beginning ending small.le available
      (fun len label simple charge pair p =>
        exterior_label_pointwise_loss tiles bottom L len label simple charge pair p)
    simpa [tilt, abs_of_nonneg (tiltNN i)] using result
  · have finite : loss ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ (squareGridCell w 3 ij)))
      rw [square_cover_excess_volume m L LNN a b c s cover]
      exact ENNReal.ofReal_ne_top
    have lower := ENNReal.toReal_mono finite (le_of_not_gt small)
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 100)] at lower
    have bound : c i ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [cover.1 i, sq_nonneg (s i)]
    have cap : squareTilt (c i) (s i) ≤ 1 :=
      (min_le_left _ _).trans (by simpa using sq_le_sq.mp bound)
    linarith
