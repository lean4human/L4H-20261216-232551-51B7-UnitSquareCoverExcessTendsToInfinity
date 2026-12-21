import SquareGrid
import TileDisplacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MeasureTheory
open scoped ENNReal

private theorem protrusion_is_excess {I : Type} [Fintype I] (tiles : I → Set (ℝ × ℝ))
    (target window part : Set (ℝ × ℝ)) (measurable : MeasurableSet part) (i : I)
    (outside : part ⊆ targetᶜ) (insideTile : part ⊆ tiles i) (insideWindow : part ⊆ window) :
    volume part ≤ excessMeasure volume tiles target window := by
  classical
  have pointwise (p : ℝ × ℝ) (hp : p ∈ part) : (1 : ℝ≥0∞) ≤ excessDensity tiles target p := by
    have notTarget : p ∉ target := outside hp
    have term : regionIndicator (tiles i) p ≤ ∑ j, regionIndicator (tiles j) p :=
      Finset.single_le_sum (f := fun j : I => regionIndicator (tiles j) p)
        (fun _ _ => bot_le) (Finset.mem_univ i)
    simpa [excessDensity, coverageMultiplicity, regionIndicator, notTarget, insideTile hp] using term
  calc
    _ = ∫⁻ _p in part, (1 : ℝ≥0∞) := by simp
    _ ≤ ∫⁻ p in part, excessDensity tiles target p := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurable] with p hp
      exact pointwise p hp
    _ = excessMeasure volume tiles target part := (withDensity_apply _ measurable).symm
    _ ≤ _ := measure_mono insideWindow

theorem small_cell_excess_forces_center_margin
    (n m : ℕ) (w L : ℝ) (ij : Fin n × Fin n) (a b c s : Fin m → ℝ)
    (i : Fin m) (unit : c i ^ 2 + s i ^ 2 = 1)
    (touch : (coveringSquare (a i) (b i) (c i) (s i) ∩ squareGridCell w 0 ij).Nonempty)
    (small : excessMeasure volume (fun t => coveringSquare (a t) (b t) (c t) (s t))
      (targetSquare L) (squareGridCell w 3 ij) < ENNReal.ofReal (1 / 100)) :
    3 / 8 < a i ∧ a i < L - 3 / 8 ∧ 3 / 8 < b i ∧ b i < L - 3 / 8 := by
  obtain ⟨⟨x, y⟩, inTile, hx, hy⟩ := touch
  change insideUnit37327 (a i) (b i) (c i) (s i) x y at inTile
  have bound := tile_point_distance_squared_to_center (a i) (b i) (c i) (s i) x y unit inTile
  have xNear : |x - a i| ≤ 1 := by
    have h : (x - a i) ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith [sq_nonneg (y - b i)]
    simpa using sq_le_sq.mp h
  have yNear : |y - b i| ≤ 1 := by
    have h : (y - b i) ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith [sq_nonneg (x - a i)]
    simpa using sq_le_sq.mp h
  have xLower : (ij.1.val : ℝ) * w ≤ x := by simpa [gridInterval] using hx.1
  have xUpper : x ≤ ((ij.1.val : ℝ) + 1) * w := by simpa [gridInterval] using hx.2
  have yLower : (ij.2.val : ℝ) * w ≤ y := by simpa [gridInterval] using hy.1
  have yUpper : y ≤ ((ij.2.val : ℝ) + 1) * w := by simpa [gridInterval] using hy.2
  have enlarge (u v : ℝ) (ux : |u - a i| ≤ 1 / 2) (vy : |v - b i| ≤ 1 / 2) :
      (u, v) ∈ squareGridCell w 3 ij := by
    have xPair := abs_le.mp xNear
    have yPair := abs_le.mp yNear
    have uPair := abs_le.mp ux
    have vPair := abs_le.mp vy
    change ((ij.1.val : ℝ) * w - 3 ≤ u ∧ u ≤ ((ij.1.val : ℝ) + 1) * w + 3) ∧
      ((ij.2.val : ℝ) * w - 3 ≤ v ∧ v ≤ ((ij.2.val : ℝ) + 1) * w + 3)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have escape (ux vx uy vy : ℝ)
      (boxArea : (vx - ux) * (vy - uy) = 3 / 256)
      (positiveX : 0 ≤ vx - ux)
      (distance : ∀ u ∈ Icc ux vx, ∀ v ∈ Icc uy vy,
        (u - a i) ^ 2 + (v - b i) ^ 2 ≤ 1 / 4)
      (outside : Icc ux vx ×ˢ Icc uy vy ⊆ (targetSquare L)ᶜ) : False := by
    let rect := Icc ux vx ×ˢ Icc uy vy
    have inTile : rect ⊆ coveringSquare (a i) (b i) (c i) (s i) := by
      rintro ⟨u, v⟩ ⟨inU, inV⟩
      exact tile_contains_centered_half_unit_disk _ _ _ _ _ _ unit (distance u inU v inV)
    have inWindow : rect ⊆ squareGridCell w 3 ij := by
      rintro ⟨u, v⟩ ⟨inU, inV⟩
      have squared := distance u inU v inV
      apply enlarge
      · have h : (u - a i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [sq_nonneg (v - b i)]
        simpa using sq_le_sq.mp h
      · have h : (v - b i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith [sq_nonneg (u - a i)]
        simpa using sq_le_sq.mp h
    have found := protrusion_is_excess (fun t => coveringSquare (a t) (b t) (c t) (s t))
      (targetSquare L) (squareGridCell w 3 ij) rect
      (measurableSet_Icc.prod measurableSet_Icc) i outside inTile inWindow
    change (volume.prod volume) (Icc ux vx ×ˢ Icc uy vy) ≤ _ at found
    rw [Measure.prod_prod, Real.volume_Icc (a := ux) (b := vx),
      Real.volume_Icc (a := uy) (b := vy), ← ENNReal.ofReal_mul positiveX,
      boxArea] at found
    have order := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 100)).mp
      (found.trans small.le)
    norm_num at order
  have squared_bounds (u v : ℝ) (one : |u| ≤ 7 / 16) (two : |v| ≤ 3 / 16) :
      u ^ 2 + v ^ 2 ≤ 1 / 4 := by
    have first := sq_le_sq.mpr (show |u| ≤ |(7 / 16 : ℝ)| by simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 16)] using one)
    have second := sq_le_sq.mpr (show |v| ≤ |(3 / 16 : ℝ)| by simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 16)] using two)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! bad
    refine escape (a i - 7 / 16) (a i - 13 / 32) (b i - 3 / 16) (b i + 3 / 16)
      (by ring) (by linarith) ?_ ?_
    · intro u hu v hv
      exact squared_bounds _ _ (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    · rintro ⟨u, v⟩ ⟨hu, _⟩ target
      exact (not_le_of_gt (show u < 0 by linarith [hu.2])) target.1.1
  · by_contra! bad
    refine escape (a i + 13 / 32) (a i + 7 / 16) (b i - 3 / 16) (b i + 3 / 16)
      (by ring) (by linarith) ?_ ?_
    · intro u hu v hv
      exact squared_bounds _ _ (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    · rintro ⟨u, v⟩ ⟨hu, _⟩ target
      exact (not_le_of_gt (show L < u by linarith [hu.1])) target.1.2
  · by_contra! bad
    refine escape (a i - 3 / 16) (a i + 3 / 16) (b i - 7 / 16) (b i - 13 / 32)
      (by ring) (by linarith) ?_ ?_
    · intro u hu v hv
      have h := squared_bounds (v - b i) (u - a i)
        (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      linarith
    · rintro ⟨u, v⟩ ⟨_, hv⟩ target
      exact (not_le_of_gt (show v < 0 by linarith [hv.2])) target.2.1
  · by_contra! bad
    refine escape (a i - 3 / 16) (a i + 3 / 16) (b i + 13 / 32) (b i + 7 / 16)
      (by ring) (by linarith) ?_ ?_
    · intro u hu v hv
      have h := squared_bounds (v - b i) (u - a i)
        (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
        (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      linarith
    · rintro ⟨u, v⟩ ⟨_, hv⟩ target
      exact (not_le_of_gt (show L < v by linarith [hv.1])) target.2.2
