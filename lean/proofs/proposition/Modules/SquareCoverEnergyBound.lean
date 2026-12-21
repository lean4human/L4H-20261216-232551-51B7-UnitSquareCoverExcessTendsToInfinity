import GridCoverEnergy

open MeasureTheory Set
open scoped ENNReal

private theorem square_tilt_le_one (c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1) :
    squareTilt c s ≤ 1 := by
  apply (min_le_left |c| |s|).trans
  have squared : c ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg s]
  simpa using sq_le_sq.mp squared

theorem square_cover_energy_from_local_excess
    (n m : ℕ) (nPos : 0 < n) (w : ℝ) (wLow : 1 ≤ w) (wHigh : w ≤ 2)
    (a b c s : Fin m → ℝ) (cover : cover37327 m ((n : ℝ) * w) a b c s)
    (C : ℝ) (nonnegativeC : 0 ≤ C) :
    let tiles := fun i : Fin m => coveringSquare (a i) (b i) (c i) (s i)
    let excess := excessMeasure volume tiles (targetSquare ((n : ℝ) * w))
    let tilt := fun i : Fin m => squareTilt (c i) (s i)
    let hits := fun (ij : Fin n × Fin n) i => (tiles i ∩ squareGridCell w 0 ij).Nonempty
    let cost := fun (ij : Fin n × Fin n) => C * (excess (squareGridCell w 3 ij)).toReal
    (∀ j i, hits (⟨0, nPos⟩, j) i → tilt i ≤ cost (⟨0, nPos⟩, j)) →
    (∀ j i, hits (j, ⟨0, nPos⟩) i → tilt i ≤ cost (j, ⟨0, nPos⟩)) →
    (∀ ij i k, hits ij i → hits ij k → |tilt i - tilt k| ≤ cost ij) →
    let D := (m : ℝ) - ((n : ℝ) * w) ^ 2
    ∑ i, tilt i ^ 2 ≤ 4 * (81 * C * D) ^ 2 + D := by
  let tiles := fun i : Fin m => coveringSquare (a i) (b i) (c i) (s i)
  let excess := excessMeasure volume tiles (targetSquare ((n : ℝ) * w))
  let tilt := fun i : Fin m => squareTilt (c i) (s i)
  let hits := fun (ij : Fin n × Fin n) i => (tiles i ∩ squareGridCell w 0 ij).Nonempty
  let cost := fun (ij : Fin n × Fin n) => C * (excess (squareGridCell w 3 ij)).toReal
  let D := (m : ℝ) - ((n : ℝ) * w) ^ 2
  change (∀ j i, hits (⟨0, nPos⟩, j) i → tilt i ≤ cost (⟨0, nPos⟩, j)) →
    (∀ j i, hits (j, ⟨0, nPos⟩) i → tilt i ≤ cost (j, ⟨0, nPos⟩)) →
    (∀ ij i k, hits ij i → hits ij k → |tilt i - tilt k| ≤ cost ij) →
    ∑ i, tilt i ^ 2 ≤ 4 * (81 * C * D) ^ 2 + D
  intro left bottom localBound
  have wPos : 0 < w := by linarith
  have areaNN : 0 ≤ (n : ℝ) * w := by positivity
  have excessNN : 0 ≤ D := sub_nonneg.mpr (area_bound_of_cover m _ areaNN a b c s cover)
  have mass : excess univ = ENNReal.ofReal D :=
    square_cover_excess_volume m _ areaNN a b c s cover
  have cellMassFinite (ij : Fin n × Fin n) : excess (squareGridCell w 3 ij) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (measure_mono (subset_univ (squareGridCell w 3 ij)))
    rw [mass]
    exact ENNReal.ofReal_ne_top
  have gridBound := square_grid_expansion_total n w wLow wHigh excess
  rw [mass] at gridBound
  have finiteBound : 81 * ENNReal.ofReal D ≠ ⊤ := by finiteness
  have gridReal := ENNReal.toReal_mono finiteBound gridBound
  rw [ENNReal.toReal_sum (fun ij _ => cellMassFinite ij), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal excessNN] at gridReal
  norm_num at gridReal
  have costNN (ij : Fin n × Fin n) : 0 ≤ cost ij := mul_nonneg nonnegativeC ENNReal.toReal_nonneg
  have totalCost : (∑ ij, cost ij) ≤ 81 * C * D := by
    unfold cost
    rw [← Finset.mul_sum]
    calc
      _ ≤ C * (81 * D) := mul_le_mul_of_nonneg_left gridReal nonnegativeC
      _ = _ := by ring
  have energy :=
    grid_cover_energy_of_local_tilt n m nPos w wPos a b c s cover tilt
      (fun i => le_min (abs_nonneg _) (abs_nonneg _))
      (fun i => square_tilt_le_one (c i) (s i) (cover.1 i))
      cost costNN hits (fun _ _ => Iff.rfl) left bottom localBound
  have totalCostNN : 0 ≤ ∑ ij, cost ij := Finset.sum_nonneg fun ij _ => costNN ij
  have comparison : w ^ 2 * (∑ ij, cost ij) ^ 2 ≤ 4 * (81 * C * D) ^ 2 := by
    have wSquared : w ^ 2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr wHigh) (show 0 ≤ 2 + w by linarith)]
    have costSquared := pow_le_pow_left₀ totalCostNN totalCost 2
    exact mul_le_mul wSquared costSquared (sq_nonneg _) (by norm_num)
  exact energy.trans (add_le_add comparison le_rfl)
