import SegmentGeometry
import ConnectedSegmentCharges
import GroupedCharges

open Set MeasureTheory
open scoped ENNReal

private theorem distinct_offsets_separated {i j : Fin 97} (different : i ≠ j) :
    1 / 128 ≤ |squareCoverOffset i - squareCoverOffset j| := by
  unfold squareCoverOffset
  rcases lt_trichotomy i.val j.val with small | equal | large
  · have gap : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt small
    rw [abs_of_nonpos (by linarith)]
    linarith
  · exact (different (Fin.ext equal)).elim
  · have gap : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt large
    rw [abs_of_nonneg (by linarith)]
    linarith

private theorem coordinate_bound_from_distance (x y δ : ℝ) (rNN : 0 ≤ δ)
    (distance : x ^ 2 + y ^ 2 ≤ δ ^ 2) : |x| ≤ δ ∧ |y| ≤ δ := by
  have left : x ^ 2 ≤ δ ^ 2 := by linarith [sq_nonneg y]
  have right : y ^ 2 ≤ δ ^ 2 := by linarith [sq_nonneg x]
  exact ⟨by simpa [abs_of_nonneg rNN] using sq_le_sq.mp left,
    by simpa [abs_of_nonneg rNN] using sq_le_sq.mp right⟩

private theorem local_charge_in_window {n : ℕ} (w δ : ℝ) (nonnegative : 0 ≤ δ) (upper : δ ≤ 1)
    (ij : Fin n × Fin n) (p q : ℝ × ℝ) (member : p ∈ squareGridCell w 2 ij)
    (distance : squaredPlaneDistance p q ≤ δ ^ 2) : q ∈ squareGridCell w 3 ij := by
  have coords := coordinate_bound_from_distance (p.1 - q.1) (p.2 - q.2) δ nonnegative distance
  have dx := abs_le.mp coords.1
  have dy := abs_le.mp coords.2
  have hx : (ij.1.val : ℝ) * w - 2 ≤ p.1 ∧ p.1 ≤ ((ij.1.val : ℝ) + 1) * w + 2 := member.1
  have hy : (ij.2.val : ℝ) * w - 2 ≤ p.2 ∧ p.2 ≤ ((ij.2.val : ℝ) + 1) * w + 2 := member.2
  change ((ij.1.val : ℝ) * w - 3 ≤ q.1 ∧ q.1 ≤ ((ij.1.val : ℝ) + 1) * w + 3) ∧
    ((ij.2.val : ℝ) * w - 3 ≤ q.2 ∧ q.2 ≤ ((ij.2.val : ℝ) + 1) * w + 3)
  exact ⟨⟨by linarith [hx.1, dx.2], by linarith [hx.2, dx.1]⟩,
    ⟨by linarith [hy.1, dy.2], by linarith [hy.2, dy.1]⟩⟩

theorem clear_strips_control_path_tilt
    {I : Type} [Fintype I]
    (n m : ℕ) (w L : ℝ) (ij : Fin n × Fin n) (a b c s : Fin m → ℝ)
    (cover : cover37327 m L a b c s)
    (o₁ o₂ e₁ e₂ length : ℝ) (unit : e₁ ^ 2 + e₂ ^ 2 = 1)
    (lenNN : 0 ≤ length) (lengthUpper : length ≤ 17 / 4)
    (first last : I) (labelSet : I → Set (ℝ × ℝ)) (chargedSet : I → Set (ℝ × ℝ))
    (tilt : I → ℝ) (closedLabels : ∀ i, IsClosed (labelSet i)) :
    let point := fun (j : Fin 97) t => planeFramePoint o₁ o₂ e₁ e₂ t (squareCoverOffset j)
    let tiles := fun i : Fin m => coveringSquare (a i) (b i) (c i) (s i)
    let loss := excessMeasure volume tiles (targetSquare L) (squareGridCell w 3 ij)
    (∀ j t, t ∈ Icc 0 length → point j t ∈ squareGridCell w 2 ij) →
    (∀ j t, t ∈ Icc 0 length → ∃ i, point j t ∈ labelSet i) →
    (∀ j, point j 0 ∈ labelSet first) → (∀ j, point j length ∈ labelSet last) →
    loss ≤ ENNReal.ofReal (1 / 100) →
    (∀ i k, i ≠ k → ∀ j t, t ∈ Icc 0 length → point j t ∈ labelSet i → point j t ∈ labelSet k →
      (∀ tile : Fin m, ∀ v : Bool × Bool,
        2 * (1 / 384 : ℝ) ^ 2 ≤ squaredPlaneDistance (point j t) (tileCorner (a tile) (b tile) (c tile) (s tile) v)) →
      ∃ charge : Set (ℝ × ℝ), MeasurableSet charge ∧
        charge ⊆ chargedSet i ∩ chargedSet k ∧
        charge ⊆ {q | squaredPlaneDistance (point j t) q ≤ (1 / 384 : ℝ) ^ 2} ∧
        ENNReal.ofReal ((1 / 384 : ℝ) ^ 2 * |tilt i - tilt k| / 2) ≤ volume charge) →
    (∀ (k : ℕ) (label : ℕ → I), Set.InjOn label (Icc 0 k) → ∀ charged : Fin k → Set (ℝ × ℝ),
      (∀ j, charged j ⊆ chargedSet (label j.val) ∩ chargedSet (label (j.val + 1))) →
      ∀ p, coverageMultiplicity charged p ≤ excessDensity tiles (targetSquare L) p) →
    |tilt first - tilt last| ≤ 6000 * loss.toReal := by
  classical
  dsimp only
  intro inWindows hasCover starts ends lossSmall available pointwise
  let point (j : Fin 97) (t : ℝ) :=
    planeFramePoint o₁ o₂ e₁ e₂ t (squareCoverOffset j)
  let tiles := fun i : Fin m => coveringSquare (a i) (b i) (c i) (s i)
  let frame := planeFrame o₁ o₂ e₁ e₂
  let window := squareGridCell w 3 ij
  let target := targetSquare L
  let strip (j : Fin 97) : Set (ℝ × ℝ) :=
    {p | |(frame p).2 - squareCoverOffset j| ≤ 1 / 384}
  obtain ⟨good, goodEnough, clear⟩ :=
    local_square_cover_has_fifty_clear_segments n m w L ij a b c s cover
      o₁ o₂ e₁ e₂ length unit lenNN lengthUpper inWindows lossSmall
  let J := {j : Fin 97 // j ∈ good}
  let groups (j : J) := strip j.val
  have disjoint : Pairwise (fun i j : J => Disjoint (groups i) (groups j)) := by
    intro i j different
    rw [Set.disjoint_left]
    intro p inI inJ
    have h := distinct_offsets_separated (show i.val ≠ j.val from fun h => different (Subtype.ext h))
    have firstBound := abs_le.mp (show |(frame p).2 - squareCoverOffset i.val| ≤ 1 / 384 from inI)
    have lastBound := abs_le.mp (show |(frame p).2 - squareCoverOffset j.val| ≤ 1 / 384 from inJ)
    have close : |squareCoverOffset i.val - squareCoverOffset j.val| ≤ 2 / 384 :=
      abs_le.mpr ⟨by linarith [firstBound.2, lastBound.1], by linarith [firstBound.1, lastBound.2]⟩
    linarith
  let segment (j : J) := point j.val '' Icc 0 length
  have tilesCover (j : J) : segment j ⊆ ⋃ t, labelSet t := by
    rintro p ⟨t, ht, rfl⟩
    exact mem_iUnion.mpr (hasCover j.val t ht)
  have head (j : J) : (segment j ∩ labelSet first).Nonempty :=
    ⟨point j.val 0, ⟨0, ⟨le_rfl, lenNN⟩, rfl⟩, starts j.val⟩
  have tail (j : J) : (segment j ∩ labelSet last).Nonempty :=
    ⟨point j.val length, ⟨length, ⟨lenNN, le_rfl⟩, rfl⟩, ends j.val⟩
  have pairCharge (j : J) (i k : I) (different : i ≠ k)
      (p : ℝ × ℝ) (onSegment : p ∈ segment j) (inI : p ∈ labelSet i) (inK : p ∈ labelSet k) :
      ∃ charge : Set (ℝ × ℝ), MeasurableSet charge ∧ charge ⊆ groups j ∩ window ∧
        charge ⊆ chargedSet i ∩ chargedSet k ∧
        ENNReal.ofReal (((1 / 384 : ℝ) ^ 2 / 2) * |tilt i - tilt k|) ≤ volume charge := by
    obtain ⟨t, ht, rfl⟩ := onSegment
    have clearEnough (i : Fin m) (v : Bool × Bool) :
        2 * (1 / 384 : ℝ) ^ 2 ≤ squaredPlaneDistance (point j.val t) (tileCorner (a i) (b i) (c i) (s i) v) :=
      (show 2 * (1 / 384 : ℝ) ^ 2 ≤ (1 / 256 : ℝ) ^ 2 by norm_num).trans
        (clear j.val j.property t ht i v)
    obtain ⟨charge, measurable, inside, close, bound⟩ :=
      available i k different j.val t ht inI inK clearEnough
    refine ⟨charge, measurable, ?_, inside, ?_⟩
    · intro q inCharge
      have h := close inCharge
      have position : frame (point j.val t) = (t, squareCoverOffset j.val) :=
        plane_frame_point_coordinates o₁ o₂ e₁ e₂ unit t _
      have frameDistance := plane_frame_squared_distance o₁ o₂ e₁ e₂ unit (point j.val t) q
      change ((frame (point j.val t)).1 - (frame q).1) ^ 2 +
        ((frame (point j.val t)).2 - (frame q).2) ^ 2 =
        squaredPlaneDistance (point j.val t) q at frameDistance
      rw [position] at frameDistance
      have dist :
          (t - (frame q).1) ^ 2 + (squareCoverOffset j.val - (frame q).2) ^ 2 ≤ (1 / 384 : ℝ) ^ 2 :=
        frameDistance.trans_le h
      have inStrip := (coordinate_bound_from_distance _ _ _ (by norm_num) dist).2
      refine ⟨?_, local_charge_in_window w (1 / 384) (by norm_num) (by norm_num) ij _ q
        (inWindows j.val t ht) h⟩
      change |(frame q).2 - squareCoverOffset j.val| ≤ 1 / 384
      rwa [abs_sub_comm]
    · simpa [div_mul_eq_mul_div] using bound
  have pathData (j : J) :=
    connected_segment_supplies_charges volume (segment j) (groups j ∩ window)
      (translated_segment_connected o₁ o₂ e₁ e₂ length (squareCoverOffset j.val))
      labelSet chargedSet tilt closedLabels (tilesCover j) first last (head j) (tail j)
      ((1 / 384 : ℝ) ^ 2 / 2) (by positivity) (pairCharge j)
  choose lengths labels charges simple measurable inside bounds lower using pathData
  have finiteLoss : excessMeasure volume tiles target window ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top lossSmall
  have total : 50 ≤ Fintype.card J := by simpa [J] using goodEnough
  exact disjoint_segment_charges_control_tilt volume tiles target window
    (measurableSet_Icc.prod measurableSet_Icc) finiteLoss groups disjoint (fun j => Fin (lengths j))
    charges measurable inside
    (fun j p _ => pointwise (lengths j) (labels j) (simple j) (charges j) (bounds j) p)
    total (|tilt first - tilt last|) (abs_nonneg _) lower
