import CornerPacking
import SegmentClearanceCount
import SquareGrid

open Set MeasureTheory
open scoped ENNReal

private theorem two_coordinate_distance_bounds (x y r : ℝ) (rNN : 0 ≤ r)
    (distance : x ^ 2 + y ^ 2 ≤ r ^ 2) : |x| ≤ r ∧ |y| ≤ r := by
  have xBound : x ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg y]
  have yBound : y ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg x]
  exact ⟨by simpa [abs_of_nonneg rNN] using sq_le_sq.mp xBound,
    by simpa [abs_of_nonneg rNN] using sq_le_sq.mp yBound⟩

private theorem offset_abs_le (j : Fin 97) : |squareCoverOffset j| ≤ 3 / 8 := by
  have upper : (j.val : ℝ) ≤ 96 := by exact_mod_cast (show j.val ≤ 96 by omega)
  have lower : 0 ≤ (j.val : ℝ) := by positivity
  unfold squareCoverOffset
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem local_square_cover_has_fifty_clear_segments
    (n m : ℕ) (w L : ℝ) (ij : Fin n × Fin n) (a b c s : Fin m → ℝ)
    (cover : cover37327 m L a b c s)
    (o₁ o₂ e₁ e₂ length : ℝ) (unit : e₁ ^ 2 + e₂ ^ 2 = 1)
    (lenNN : 0 ≤ length) (lenUpper : length ≤ 17 / 4)
    (segmentsInWindow : ∀ j : Fin 97, ∀ t ∈ Icc 0 length,
      planeFramePoint o₁ o₂ e₁ e₂ t (squareCoverOffset j) ∈ squareGridCell w 2 ij)
    (small : excessMeasure volume (fun i => coveringSquare (a i) (b i) (c i) (s i))
        (targetSquare L) (squareGridCell w 3 ij) ≤ ENNReal.ofReal (1 / 100)) :
    ∃ good : Finset (Fin 97), 50 ≤ good.card ∧
      ∀ j ∈ good, ∀ t ∈ Icc 0 length, ∀ i : Fin m, ∀ vertex : Bool × Bool,
        let point := planeFramePoint o₁ o₂ e₁ e₂ t (squareCoverOffset j)
        let corner := tileCorner (a i) (b i) (c i) (s i) vertex
        (1 / 256 : ℝ) ^ 2 ≤ (point.1 - corner.1) ^ 2 + (point.2 - corner.2) ^ 2 := by
  classical
  let frame := planeFrame o₁ o₂ e₁ e₂
  let point (j : Fin 97) (t : ℝ) := planeFramePoint o₁ o₂ e₁ e₂ t (squareCoverOffset j)
  let corner (label : Fin m × (Bool × Bool)) :=
    tileCorner (a label.1) (b label.1) (c label.1) (s label.1) label.2
  let selected := Finset.univ.filter fun label : Fin m × (Bool × Bool) =>
    ∃ j : Fin 97, ∃ t ∈ Icc 0 length,
      ((point j t).1 - (corner label).1) ^ 2 + ((point j t).2 - (corner label).2) ^ 2 <
        (1 / 256 : ℝ) ^ 2
  let rectangle := frame ⁻¹' (Icc (-(1 / 256 + 1 / 2)) (length + 1 / 256 + 1 / 2) ×ˢ
    Icc (-(3 / 8 + 1 / 256 + 1 / 2)) (3 / 8 + 1 / 256 + 1 / 2))
  have preserving := plane_frame_preserves_volume o₁ o₂ e₁ e₂ unit
  have rectangleMeas : MeasurableSet rectangle :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage preserving.measurable
  have coverage : targetSquare L ⊆ ⋃ i, coveringSquare (a i) (b i) (c i) (s i) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨i, inside⟩ := cover.2 x y hx.1 hx.2 hy.1 hy.2
    exact mem_iUnion.mpr ⟨i, inside⟩
  have sectorsInside (label : Fin m × (Bool × Bool)) (sel : label ∈ selected) :
      tileCornerSector (a label.1) (b label.1) (c label.1) (s label.1) label.2 ⊆
        rectangle ∩ squareGridCell w 3 ij := by
    obtain ⟨j,t,inT,close⟩ := (Finset.mem_filter.mp sel).2
    intro p mem
    have near := tile_corner_sector_close _ _ _ _ (cover.1 label.1) label.2 p mem
    have localPoint : point j t ∈ squareGridCell w 2 ij := segmentsInWindow j t inT
    have localNear := two_coordinate_distance_bounds _ _ (1 / 256) (by norm_num) close.le
    have sectorNear := two_coordinate_distance_bounds
      (p.1 - (corner label).1) (p.2 - (corner label).2) (1 / 2) (by norm_num)
      (by norm_num; exact near)
    have qX := abs_le.mp localNear.1
    have qY := abs_le.mp localNear.2
    have pX := abs_le.mp sectorNear.1
    have pY := abs_le.mp sectorNear.2
    have closeInFrame := plane_frame_squared_distance o₁ o₂ e₁ e₂ unit (point j t) (corner label)
    have nearInFrame := plane_frame_squared_distance o₁ o₂ e₁ e₂ unit p (corner label)
    have atPoint : frame (point j t) = (t, squareCoverOffset j) :=
      plane_frame_point_coordinates o₁ o₂ e₁ e₂ unit t _
    change ((frame (point j t)).1 - (frame (corner label)).1) ^ 2 +
      ((frame (point j t)).2 - (frame (corner label)).2) ^ 2 = _ at closeInFrame
    rw [atPoint] at closeInFrame
    have frameNear := two_coordinate_distance_bounds _ _ (1 / 256) (by norm_num)
      (by rw [closeInFrame]; exact close.le)
    have sectorFrameNear := two_coordinate_distance_bounds _ _ (1 / 2) (by norm_num)
      (by rw [nearInFrame]; norm_num; exact near)
    constructor
    · have fx := abs_le.mp frameNear.1
      have fy := abs_le.mp frameNear.2
      have px := abs_le.mp sectorFrameNear.1
      have py := abs_le.mp sectorFrameNear.2
      have offset := abs_le.mp (offset_abs_le j)
      change (-(1 / 256 + 1 / 2) ≤ (frame p).1 ∧ (frame p).1 ≤ length + 1 / 256 + 1 / 2) ∧
        (-(3 / 8 + 1 / 256 + 1 / 2) ≤ (frame p).2 ∧ (frame p).2 ≤ 3 / 8 + 1 / 256 + 1 / 2)
      exact ⟨⟨by linarith [inT.1, fx.2, px.1], by linarith [inT.2, fx.1, px.2]⟩,
        ⟨by linarith [offset.1, fy.2, py.1], by linarith [offset.2, fy.1, py.2]⟩⟩
    · obtain ⟨hx,hy⟩ := localPoint
      change ((ij.1.val : ℝ) * w - 3 ≤ p.1 ∧ p.1 ≤ ((ij.1.val : ℝ) + 1) * w + 3) ∧
        ((ij.2.val : ℝ) * w - 3 ≤ p.2 ∧ p.2 ≤ ((ij.2.val : ℝ) + 1) * w + 3)
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  let A : ℝ := (17 / 4 + 2 * (1 / 256) + 1) * (3 / 4 + 2 * (1 / 256) + 1)
  have rectangleVolume : volume rectangle ≤ ENNReal.ofReal A := by
    unfold rectangle
    rw [preserving.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
    change (volume.prod volume) (_ ×ˢ _) ≤ _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ length + 1 / 256 + 1 / 2 - -(1 / 256 + 1 / 2))]
    apply ENNReal.ofReal_le_ofReal
    dsimp [A]
    nlinarith
  have packed := packed_corner_sectors_pay_for_selected_vertices a b c s cover.1 (targetSquare L)
    (squareGridCell w 3 ij) rectangle (measurableSet_Icc.prod measurableSet_Icc)
    (measurableSet_Icc.prod measurableSet_Icc) rectangleMeas coverage selected sectorsInside
  have packedUpper := packed.trans (add_le_add rectangleVolume small)
  rw [← ENNReal.ofReal_add (by dsimp [A]; positivity) (by norm_num)] at packedUpper
  have packedReal := (ENNReal.ofReal_le_ofReal_iff (by dsimp [A]; positivity)).mp packedUpper
  obtain ⟨good, enough, clear⟩ := square_cover_fifty_clear_offsets
    selected (fun label => (frame (corner label)).2) packedReal
  refine ⟨good, enough, ?_⟩
  intro j goodJ t ht i vertex
  change (1 / 256 : ℝ) ^ 2 ≤
    ((point j t).1 - (corner (i, vertex)).1) ^ 2 + ((point j t).2 - (corner (i, vertex)).2) ^ 2
  by_contra! tooClose
  have sel : (i, vertex) ∈ selected :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, t, ht, tooClose⟩
  have projection := clear j goodJ (i, vertex) sel
  have distance := plane_frame_squared_distance o₁ o₂ e₁ e₂ unit (point j t) (corner (i, vertex))
  change ((frame (point j t)).1 - (frame (corner (i, vertex))).1) ^ 2 +
    ((frame (point j t)).2 - (frame (corner (i, vertex))).2) ^ 2 = _ at distance
  rw [show frame (point j t) = (t, squareCoverOffset j) from
    plane_frame_point_coordinates o₁ o₂ e₁ e₂ unit _ _] at distance
  dsimp only at distance
  have projSq : (1 / 256 : ℝ) ^ 2 ≤
      ((frame (corner (i, vertex))).2 - squareCoverOffset j) ^ 2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 256)] using projection)
  nlinarith [sq_nonneg (t - (frame (corner (i, vertex))).1)]
