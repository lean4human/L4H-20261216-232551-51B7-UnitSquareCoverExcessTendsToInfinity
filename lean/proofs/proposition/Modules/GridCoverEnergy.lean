import GridTiltSum
import CoverEnergy
import HalfDiskTilt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.ENNReal.BigOperators

open MeasureTheory Set
open scoped ENNReal

private theorem square_grid_neighbors_share_covering_tile_vertical (n m : ℕ) (w : ℝ)
    (hw : 0 ≤ w) (a b c s : Fin m → ℝ) (cover : cover37327 m ((n : ℝ) * w) a b c s)
    (k : ℕ) (hk : k + 1 < n) (j : Fin n) :
    ∃ t : Fin m,
      (coveringSquare (a t) (b t) (c t) (s t) ∩ squareGridCell w 0 (j, ⟨k, by omega⟩)).Nonempty ∧
      (coveringSquare (a t) (b t) (c t) (s t) ∩ squareGridCell w 0 (j, ⟨k + 1, hk⟩)).Nonempty := by
  have flip_point (t : Fin m) (x y : ℝ) :
      insideUnit37327 (a t) (b t) (c t) (s t) x y ↔
      insideUnit37327 (b t) (a t) (c t) (-s t) y x := by
    unfold insideUnit37327
    rw [show c t * (y - b t) + -s t * (x - a t) = c t * (y - b t) - s t * (x - a t) by ring,
      show c t * (x - a t) - -s t * (y - b t) = c t * (x - a t) + s t * (y - b t) by ring]
    exact and_comm
  have flipped : cover37327 m ((n : ℝ) * w) b a c (fun t => -s t) := by
    refine ⟨fun t => by simpa using cover.1 t, ?_⟩
    intro y x y0 yL x0 xL
    obtain ⟨t, h⟩ := cover.2 x y x0 xL y0 yL
    exact ⟨t, (flip_point t x y).mp h⟩
  obtain ⟨t, first, second⟩ :=
    square_grid_neighbors_share_a_covering_tile n m w hw b a c (fun t => -s t) flipped k hk j
  have transfer (i : Fin n) :
      (coveringSquare (b t) (a t) (c t) (-s t) ∩ squareGridCell w 0 (i, j)).Nonempty →
      (coveringSquare (a t) (b t) (c t) (s t) ∩ squareGridCell w 0 (j, i)).Nonempty := by
    rintro ⟨⟨y, x⟩, inTile, hx, hy⟩
    exact ⟨(x, y), (flip_point t x y).mpr inTile, hy, hx⟩
  exact ⟨t, transfer _ first, transfer _ second⟩

private theorem grid_cell_volume (n : ℕ) (w : ℝ) (nonnegative : 0 ≤ w)
    (ij : Fin n × Fin n) : volume (squareGridCell w 0 ij) = ENNReal.ofReal (w ^ 2) := by
  change (volume.prod volume) (gridInterval w 0 ij.1 ×ˢ gridInterval w 0 ij.2) = _
  rw [Measure.prod_prod]
  have length (i : Fin n) : volume (gridInterval w 0 i) = ENNReal.ofReal w := by
    rw [gridInterval, Real.volume_Icc]
    congr 1
    ring
  rw [length, length, ← ENNReal.ofReal_mul nonnegative, pow_two]

theorem grid_cover_energy_of_local_tilt
    (n m : ℕ) (nPos : 0 < n) (w : ℝ) (wPos : 0 < w)
    (a b c s : Fin m → ℝ) (cover : cover37327 m ((n : ℝ) * w) a b c s)
    (tilt : Fin m → ℝ) (nonnegativeTilts : ∀ i, 0 ≤ tilt i) (unitTilts : ∀ i, tilt i ≤ 1)
    (cost : Fin n × Fin n → ℝ) (nonnegativeCosts : ∀ ij, 0 ≤ cost ij)
    (hit : (Fin n × Fin n) → Fin m → Prop)
    (hitDef : ∀ i j, hit j i ↔
      (coveringSquare (a i) (b i) (c i) (s i) ∩ squareGridCell w 0 j).Nonempty)
    (left : ∀ j i, hit (⟨0, nPos⟩, j) i → tilt i ≤ cost (⟨0, nPos⟩, j))
    (bottom : ∀ j i, hit (j, ⟨0, nPos⟩) i → tilt i ≤ cost (j, ⟨0, nPos⟩))
    (localBound : ∀ j i k, hit j i → hit j k → |tilt i - tilt k| ≤ cost j) :
    ∑ i, tilt i ^ 2 ≤ w ^ 2 * (∑ j, cost j) ^ 2 + ((m : ℝ) - ((n : ℝ) * w) ^ 2) := by
  let row (j : Fin n) : ℝ := ∑ i, cost (i, j)
  let col (j : Fin n) : ℝ := ∑ i, cost (j, i)
  have rowNN (j : Fin n) : 0 ≤ row j := Finset.sum_nonneg fun i _ => nonnegativeCosts (i, j)
  have colNN (j : Fin n) : 0 ≤ col j := Finset.sum_nonneg fun i _ => nonnegativeCosts (j, i)
  have rowBound (ij : Fin n × Fin n) (i : Fin m) (member : hit ij i) : tilt i ≤ row ij.2 := by
    apply tilt_bound_along_strip n nPos (fun k => hit (k, ij.2)) tilt (fun k => cost (k, ij.2))
      (fun k => nonnegativeCosts (k, ij.2)) (fun k => left ij.2 k) ?_
      (fun k t u => localBound (k, ij.2) t u) ij.1 i member
    intro k hk
    obtain ⟨t, first, second⟩ :=
      square_grid_neighbors_share_a_covering_tile n m w wPos.le a b c s cover k hk ij.2
    exact ⟨t, (hitDef _ _).mpr first, (hitDef _ _).mpr second⟩
  have colBound (ij : Fin n × Fin n) (i : Fin m) (member : hit ij i) : tilt i ≤ col ij.1 := by
    apply tilt_bound_along_strip n nPos (fun k => hit (ij.1, k)) tilt (fun k => cost (ij.1, k))
      (fun k => nonnegativeCosts (ij.1, k)) (fun k => bottom ij.1 k) ?_
      (fun k t u => localBound (ij.1, k) t u) ij.2 i member
    intro k hk
    obtain ⟨t, first, second⟩ :=
      square_grid_neighbors_share_covering_tile_vertical n m w wPos.le a b c s cover k hk ij.1
    exact ⟨t, (hitDef _ _).mpr first, (hitDef _ _).mpr second⟩
  let tiles := fun i : Fin m => coveringSquare (a i) (b i) (c i) (s i)
  let cells := fun ij : Fin n × Fin n => squareGridCell w 0 ij
  let region := targetSquare ((n : ℝ) * w)
  have targetCovered : region ⊆ ⋃ i, tiles i := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨i, inside⟩ := cover.2 x y hx.1 hx.2 hy.1 hy.2
    exact mem_iUnion.mpr ⟨i, inside⟩
  have targetGrid : region ⊆ ⋃ j, cells j := square_grid_covers_target n nPos w wPos
  have localEnergy (i : Fin m) (ij : Fin n × Fin n) (p : ℝ × ℝ)
      (inTile : p ∈ tiles i) (inCell : p ∈ cells ij) :
      ENNReal.ofReal (tilt i ^ 2) ≤ ENNReal.ofReal (col ij.1 * row ij.2) := by
    have member := (hitDef i ij).mpr ⟨p, inTile, inCell⟩
    apply ENNReal.ofReal_le_ofReal
    rw [pow_two]
    exact mul_le_mul (colBound ij i member) (rowBound ij i member)
      (nonnegativeTilts i) (colNN ij.1)
  have energy := weighted_cover_energy_le volume tiles cells
    (fun i => ENNReal.ofReal (tilt i ^ 2))
    (fun ij => ENNReal.ofReal (col ij.1 * row ij.2)) region
    (fun _ => measurableSet_coveringSquare _ _ _ _)
    (fun _ => measurableSet_Icc.prod measurableSet_Icc)
    (fun i => unit_covering_square_volume _ _ _ _ (cover.1 i))
    (fun i => by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have squared := pow_le_pow_left₀ (nonnegativeTilts i) (unitTilts i) 2
      simpa using squared)
    targetCovered targetGrid localEnergy
  have sumRows : ∑ j, row j = ∑ ij, cost ij := by
    unfold row
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have sumCols : ∑ i, col i = ∑ ij, cost ij := by
    unfold col
    rw [Fintype.sum_prod_type]
  have productSums :
      ∑ ij : Fin n × Fin n, col ij.1 * row ij.2 = (∑ ij, cost ij) ^ 2 := by
    calc
      _ = (∑ i, col i) * (∑ j, row j) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = _ := by rw [sumCols, sumRows, pow_two]
  have cellSum :
      (∑ ij, ENNReal.ofReal (col ij.1 * row ij.2) * volume (cells ij)) =
      ENNReal.ofReal (w ^ 2 * (∑ ij, cost ij) ^ 2) := by
    calc
      _ = ∑ ij : Fin n × Fin n, ENNReal.ofReal (w ^ 2 * (col ij.1 * row ij.2)) := by
        apply Finset.sum_congr rfl
        intro ij _
        rw [grid_cell_volume n w wPos.le, mul_comm, ENNReal.ofReal_mul (sq_nonneg w)]
      _ = ENNReal.ofReal (w ^ 2 * (∑ ij, cost ij) ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ => mul_nonneg (sq_nonneg w)
          (mul_nonneg (colNN ij.1) (rowNN ij.2))), ← Finset.mul_sum, productSums]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (tilt i)), cellSum] at energy
  have sideNN : 0 ≤ (n : ℝ) * w := by positivity
  have excessNonneg : 0 ≤ (m : ℝ) - ((n : ℝ) * w) ^ 2 :=
    sub_nonneg.mpr (area_bound_of_cover m _ sideNN a b c s cover)
  rw [show excessMeasure volume tiles region univ = ENNReal.ofReal ((m : ℝ) - ((n : ℝ) * w) ^ 2)
      from square_cover_excess_volume m _ sideNN a b c s cover,
    ← ENNReal.ofReal_add (by positivity) excessNonneg] at energy
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp energy
