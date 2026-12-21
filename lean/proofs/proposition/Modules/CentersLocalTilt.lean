import PairLocalTilt

open Set MeasureTheory
open scoped ENNReal

private theorem offset_le_three_eighths (j : Fin 97) : |squareCoverOffset j| ≤ 3 / 8 := by
  have upper : (j.val : ℝ) ≤ 96 := by exact_mod_cast (show j.val ≤ 96 by omega)
  unfold squareCoverOffset
  exact abs_le.mpr ⟨by linarith [show 0 ≤ (j.val : ℝ) by positivity], by linarith⟩

private theorem complex_norm_sq_distance (p q : ℝ × ℝ) :
    ‖(⟨p.1, p.2⟩ : ℂ) - ⟨q.1, q.2⟩‖ ^ 2 = squaredPlaneDistance p q := by
  rw [← Complex.normSq_eq_norm_sq]
  change (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2) = _
  unfold squaredPlaneDistance
  ring

private theorem length_between_tile_centers
    {n : ℕ} (w : ℝ) (high : w ≤ 2) (ij : Fin n × Fin n)
    (a b c s a' b' c' s' : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (unit' : c' ^ 2 + s' ^ 2 = 1)
    (touch : (coveringSquare a b c s ∩ squareGridCell w 0 ij).Nonempty)
    (touch' : (coveringSquare a' b' c' s' ∩ squareGridCell w 0 ij).Nonempty) :
    Real.sqrt (squaredPlaneDistance (a, b) (a', b')) ≤ 17 / 4 := by
  obtain ⟨⟨x,y⟩, firstTile, hx, hy⟩ := touch
  obtain ⟨⟨x',y'⟩, lastTile, hx', hy'⟩ := touch'
  have first := tile_point_distance_squared_to_center a b c s x y unit firstTile
  have last := tile_point_distance_squared_to_center a' b' c' s' x' y' unit' lastTile
  let z : ℂ := ⟨a, b⟩
  let z' : ℂ := ⟨a', b'⟩
  let p : ℂ := ⟨x,y⟩
  let p' : ℂ := ⟨x',y'⟩
  have normFirst : ‖p - z‖ ≤ 17 / 24 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    change ‖(⟨x, y⟩ : ℂ) - ⟨a, b⟩‖ ^ 2 ≤ _
    rw [complex_norm_sq_distance (x, y) (a, b)]
    change (x - a) ^ 2 + (y - b) ^ 2 ≤ _
    linarith
  have normLast : ‖p' - z'‖ ≤ 17 / 24 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    change ‖(⟨x', y'⟩ : ℂ) - ⟨a', b'⟩‖ ^ 2 ≤ _
    rw [complex_norm_sq_distance (x', y') (a', b')]
    change (x' - a') ^ 2 + (y' - b') ^ 2 ≤ _
    linarith
  have hxLo : (ij.1.val : ℝ) * w ≤ x := by simpa [gridInterval] using hx.1
  have hxHi : x ≤ ((ij.1.val : ℝ) + 1) * w := by simpa [gridInterval] using hx.2
  have hyLo : (ij.2.val : ℝ) * w ≤ y := by simpa [gridInterval] using hy.1
  have hyHi : y ≤ ((ij.2.val : ℝ) + 1) * w := by simpa [gridInterval] using hy.2
  have hx'Lo : (ij.1.val : ℝ) * w ≤ x' := by simpa [gridInterval] using hx'.1
  have hx'Hi : x' ≤ ((ij.1.val : ℝ) + 1) * w := by simpa [gridInterval] using hx'.2
  have hy'Lo : (ij.2.val : ℝ) * w ≤ y' := by simpa [gridInterval] using hy'.1
  have hy'Hi : y' ≤ ((ij.2.val : ℝ) + 1) * w := by simpa [gridInterval] using hy'.2
  have normMiddle : ‖p - p'‖ ≤ 17 / 6 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    change ‖(⟨x, y⟩ : ℂ) - ⟨x', y'⟩‖ ^ 2 ≤ _
    rw [complex_norm_sq_distance (x, y) (x', y')]
    change (x - x') ^ 2 + (y - y') ^ 2 ≤ _
    have xb := sq_le_sq' (show -(2 : ℝ) ≤ x - x' by linarith) (show x - x' ≤ 2 by linarith)
    have yb := sq_le_sq' (show -(2 : ℝ) ≤ y - y' by linarith) (show y - y' ≤ 2 by linarith)
    linarith
  have normTotal : ‖z - z'‖ ≤ 17 / 4 := by
    have firstStep := norm_sub_le z p
    have pathPiece := norm_sub_le (z - p) (z' - p')
    have nearEnd := norm_add_le (z - p - (z' - p')) (p - p')
    have equal : z - p - (z' - p') + (p - p') = z - z' := by ring
    rw [equal] at nearEnd
    rw [norm_sub_rev z p, norm_sub_rev z' p'] at pathPiece
    linarith
  rw [← complex_norm_sq_distance (a,b) (a',b'), Real.sqrt_sq (norm_nonneg _)]
  exact normTotal

private theorem offset_point_in_tile (a b c s e f off : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (frameUnit : e ^ 2 + f ^ 2 = 1) (bound : |off| ≤ 3 / 8) :
    planeFramePoint a b e f 0 off ∈ coveringSquare a b c s := by
  apply tile_contains_centered_half_unit_disk _ _ _ _ _ _ unit
  unfold planeFramePoint
  dsimp only
  have sqBound : off ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := sq_le_sq.mpr (by
    simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)] using bound)
  have identity : (a + e * 0 - f * off - a) ^ 2 + (b + f * 0 + e * off - b) ^ 2 =
      off ^ 2 := by linear_combination off ^ 2 * frameUnit
  rw [identity]
  linarith

private theorem centered_offsets {n : ℕ} (w L : ℝ) (ij : Fin n × Fin n)
    (a b a' b' e f length : ℝ) (unit : e ^ 2 + f ^ 2 = 1)
    (lenNN : 0 ≤ length) (shiftX : a + e * length = a') (shiftY : b + f * length = b')
    (head : (a,b) ∈ squareGridCell w 1 ij) (tail : (a',b') ∈ squareGridCell w 1 ij)
    (box : a ∈ Icc (3 / 8) (L - 3 / 8) ∧ b ∈ Icc (3 / 8) (L - 3 / 8))
    (box' : a' ∈ Icc (3 / 8) (L - 3 / 8) ∧ b' ∈ Icc (3 / 8) (L - 3 / 8))
    (j : Fin 97) (t : ℝ) (within : t ∈ Icc 0 length) :
    planeFramePoint a b e f t (squareCoverOffset j) ∈ squareGridCell w 2 ij ∧
      planeFramePoint a b e f t (squareCoverOffset j) ∈ targetSquare L := by
  let x0 := (ij.1.val : ℝ) * w - 2
  let y0 := (ij.2.val : ℝ) * w - 2
  have headX : a - x0 ∈ Icc (3 / 8) ((w + 4) - 3 / 8) := by
    have h : (ij.1.val : ℝ) * w - 1 ≤ a ∧ a ≤ ((ij.1.val : ℝ) + 1) * w + 1 := head.1
    exact ⟨by dsimp [x0]; nlinarith [h.1], by dsimp [x0]; nlinarith [h.2]⟩
  have headY : b - y0 ∈ Icc (3 / 8) ((w + 4) - 3 / 8) := by
    have h : (ij.2.val : ℝ) * w - 1 ≤ b ∧ b ≤ ((ij.2.val : ℝ) + 1) * w + 1 := head.2
    exact ⟨by dsimp [y0]; nlinarith [h.1], by dsimp [y0]; nlinarith [h.2]⟩
  have tailX : a' - x0 ∈ Icc (3 / 8) ((w + 4) - 3 / 8) := by
    have h : (ij.1.val : ℝ) * w - 1 ≤ a' ∧ a' ≤ ((ij.1.val : ℝ) + 1) * w + 1 := tail.1
    exact ⟨by dsimp [x0]; nlinarith [h.1], by dsimp [x0]; nlinarith [h.2]⟩
  have tailY : b' - y0 ∈ Icc (3 / 8) ((w + 4) - 3 / 8) := by
    have h : (ij.2.val : ℝ) * w - 1 ≤ b' ∧ b' ≤ ((ij.2.val : ℝ) + 1) * w + 1 := tail.2
    exact ⟨by dsimp [y0]; nlinarith [h.1], by dsimp [y0]; nlinarith [h.2]⟩
  have applyBox (side A B A' B' : ℝ) (shiftX : A + e * length = A') (shiftY : B + f * length = B')
      (x : A ∈ Icc (3 / 8) (side - 3 / 8)) (y : B ∈ Icc (3 / 8) (side - 3 / 8))
      (x' : A' ∈ Icc (3 / 8) (side - 3 / 8)) (y' : B' ∈ Icc (3 / 8) (side - 3 / 8)) :
      planeFramePoint A B e f t (squareCoverOffset j) ∈ targetSquare side := by
    by_cases positive : 0 < length
    · exact square_offsets_in_centered_target side A B A' B' e f length unit positive
        shiftX shiftY x y x' y' t _ within (offset_le_three_eighths j)
    · have zero : length = 0 := by linarith
      have tZero : t = 0 := by linarith [within.1, within.2]
      rw [tZero]
      have ec : |e| ≤ 1 := by
        have h : e ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg f]
        simpa using sq_le_sq.mp h
      have fc : |f| ≤ 1 := by
        have h : f ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg e]
        simpa using sq_le_sq.mp h
      have off := offset_le_three_eighths j
      have xOff : |f * squareCoverOffset j| ≤ 3 / 8 := by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul fc off (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have yOff : |e * squareCoverOffset j| ≤ 3 / 8 := by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul ec off (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have dx := abs_le.mp xOff
      have dy := abs_le.mp yOff
      change (0 ≤ A + e * 0 - f * squareCoverOffset j ∧ A + e * 0 - f * squareCoverOffset j ≤ side) ∧
        (0 ≤ B + f * 0 + e * squareCoverOffset j ∧ B + f * 0 + e * squareCoverOffset j ≤ side)
      exact ⟨⟨by linarith [x.1, dx.2], by linarith [x.2, dx.1]⟩,
        ⟨by linarith [y.1, dy.1], by linarith [y.2, dy.2]⟩⟩
  have window := applyBox (w + 4) (a - x0) (b - y0) (a' - x0) (b' - y0)
    (by linarith) (by linarith) headX headY tailX tailY
  have inTarget := applyBox L a b a' b' shiftX shiftY box.1 box.2 box'.1 box'.2
  refine ⟨?_, inTarget⟩
  have hx := window.1
  have hy := window.2
  change (0 ≤ a - x0 + e * t - f * squareCoverOffset j ∧
      a - x0 + e * t - f * squareCoverOffset j ≤ w + 4) at hx
  change (0 ≤ b - y0 + f * t + e * squareCoverOffset j ∧
      b - y0 + f * t + e * squareCoverOffset j ≤ w + 4) at hy
  change ((ij.1.val : ℝ) * w - 2 ≤ a + e * t - f * squareCoverOffset j ∧
      a + e * t - f * squareCoverOffset j ≤ ((ij.1.val : ℝ) + 1) * w + 2) ∧
    ((ij.2.val : ℝ) * w - 2 ≤ b + f * t + e * squareCoverOffset j ∧
      b + f * t + e * squareCoverOffset j ≤ ((ij.2.val : ℝ) + 1) * w + 2)
  dsimp [x0, y0] at hx hy
  exact ⟨⟨by linarith [hx.1], by nlinarith [hx.2]⟩, ⟨by linarith [hy.1], by nlinarith [hy.2]⟩⟩


theorem same_cell_tilt_difference_bound
    (n m : ℕ) (w L : ℝ) (high : w ≤ 2) (LNN : 0 ≤ L)
    (ij : Fin n × Fin n) (a b c s : Fin m → ℝ) (cover : cover37327 m L a b c s)
    (i k : Fin m) :
    let tiles := fun t : Fin m => coveringSquare (a t) (b t) (c t) (s t)
    let loss := excessMeasure volume tiles (targetSquare L) (squareGridCell w 3 ij)
    (tiles i ∩ squareGridCell w 0 ij).Nonempty →
    (tiles k ∩ squareGridCell w 0 ij).Nonempty →
    |squareTilt (c i) (s i) - squareTilt (c k) (s k)| ≤ 6000 * loss.toReal := by
  dsimp only
  intro first last
  let tiles := fun t : Fin m => coveringSquare (a t) (b t) (c t) (s t)
  let loss := excessMeasure volume tiles (targetSquare L)
  by_cases small : loss (squareGridCell w 3 ij) < ENNReal.ofReal (1 / 100)
  · have margin := small_cell_excess_forces_center_margin n m w L ij a b c s i
      (cover.1 i) first small
    have margin' := small_cell_excess_forces_center_margin n m w L ij a b c s k
      (cover.1 k) last small
    have loc := tile_center_in_expanded_cell w ij (a i) (b i) (c i) (s i) (cover.1 i) first
    have loc' := tile_center_in_expanded_cell w ij (a k) (b k) (c k) (s k) (cover.1 k) last
    let length := Real.sqrt (squaredPlaneDistance (a i,b i) (a k,b k))
    have lenNN : 0 ≤ length := Real.sqrt_nonneg _
    have lenHigh := length_between_tile_centers w high ij
      (a i) (b i) (c i) (s i) (a k) (b k) (c k) (s k) (cover.1 i) (cover.1 k) first last
    have lenSq : length ^ 2 = (a i - a k) ^ 2 + (b i - b k) ^ 2 :=
      Real.sq_sqrt (by unfold squaredPlaneDistance; positivity)
    have orientation : ∃ e f : ℝ, e ^ 2 + f ^ 2 = 1 ∧
        a i + e * length = a k ∧ b i + f * length = b k := by
      by_cases zero : length = 0
      · rw [zero] at lenSq
        have xEq : a i = a k := by nlinarith [sq_nonneg (b i - b k)]
        have yEq : b i = b k := by nlinarith [sq_nonneg (a i - a k)]
        exact ⟨1, 0, by norm_num, by simp [zero, xEq], by simp [zero, yEq]⟩
      · refine ⟨(a k - a i) / length, (b k - b i) / length, ?_, ?_, ?_⟩
        · field_simp
          nlinarith
        · rw [div_mul_cancel₀ _ zero]
          ring
        · rw [div_mul_cancel₀ _ zero]
          ring
    obtain ⟨e,f,unit,sx,sy⟩ := orientation
    have endpoints (j : Fin 97) :
        planeFramePoint (a i) (b i) e f length (squareCoverOffset j) =
          planeFramePoint (a k) (b k) e f 0 (squareCoverOffset j) := by
      unfold planeFramePoint
      rw [sx, sy]
      simp
    have segments (j : Fin 97) (t : ℝ) (ht : t ∈ Icc 0 length) :=
      centered_offsets w L ij (a i) (b i) (a k) (b k) e f length unit
        lenNN sx sy loc loc'
        ⟨⟨margin.1.le, margin.2.1.le⟩, ⟨margin.2.2.1.le, margin.2.2.2.le⟩⟩
        ⟨⟨margin'.1.le, margin'.2.1.le⟩, ⟨margin'.2.2.1.le, margin'.2.2.2.le⟩⟩ j t ht
    have endInside (j : Fin 97) :
        planeFramePoint (a i) (b i) e f length (squareCoverOffset j) ∈ tiles k := by
      rw [endpoints]
      exact offset_point_in_tile (a k) (b k) (c k) (s k) e f _ (cover.1 k)
        unit (offset_le_three_eighths j)
    exact clear_translated_segments_bound_local_pair_tilt n m w L ij a b c s cover
      (a i) (b i) e f length unit lenNN lenHigh i k
      (fun j t ht => (segments j t ht).1) (fun j t ht => (segments j t ht).2)
      (fun j => offset_point_in_tile (a i) (b i) (c i) (s i) e f _ (cover.1 i)
        unit (offset_le_three_eighths j))
      endInside small.le
  · have finite : loss (squareGridCell w 3 ij) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ (squareGridCell w 3 ij)))
      rw [show loss univ = ENNReal.ofReal ((m : ℝ) - L ^ 2) from square_cover_excess_volume m L LNN a b c s cover]
      exact ENNReal.ofReal_ne_top
    have lower := ENNReal.toReal_mono finite (le_of_not_gt small)
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 100)] at lower
    have tiltBoth (t : Fin m) : 0 ≤ squareTilt (c t) (s t) ∧ squareTilt (c t) (s t) ≤ 1 := by
      have bound : c t ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [cover.1 t, sq_nonneg (s t)]
      exact ⟨le_min (abs_nonneg _) (abs_nonneg _),
        (min_le_left _ _).trans (by simpa using sq_le_sq.mp bound)⟩
    apply abs_le.mpr
    exact ⟨by linarith [(tiltBoth i).1, (tiltBoth k).2],
      by linarith [(tiltBoth k).1, (tiltBoth i).2]⟩
