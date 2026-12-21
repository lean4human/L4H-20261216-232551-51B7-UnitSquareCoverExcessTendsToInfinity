import StripPathLocalTilt

open Set MeasureTheory
open scoped ENNReal

theorem clear_translated_segments_bound_local_pair_tilt
    (n m : ℕ) (w L : ℝ) (ij : Fin n × Fin n) (a b c s : Fin m → ℝ)
    (cover : cover37327 m L a b c s)
    (o₁ o₂ e₁ e₂ length : ℝ) (unit : e₁ ^ 2 + e₂ ^ 2 = 1)
    (lenNN : 0 ≤ length) (lengthUpper : length ≤ 17 / 4)
    (first last : Fin m) :
    let point := fun (j : Fin 97) t => planeFramePoint o₁ o₂ e₁ e₂ t (squareCoverOffset j)
    let tiles := fun i : Fin m => coveringSquare (a i) (b i) (c i) (s i)
    let loss := excessMeasure volume tiles (targetSquare L) (squareGridCell w 3 ij)
    (∀ j t, t ∈ Icc 0 length → point j t ∈ squareGridCell w 2 ij) →
    (∀ j t, t ∈ Icc 0 length → point j t ∈ targetSquare L) →
    (∀ j, point j 0 ∈ tiles first) → (∀ j, point j length ∈ tiles last) →
    loss ≤ ENNReal.ofReal (1 / 100) →
    |squareTilt (c first) (s first) - squareTilt (c last) (s last)| ≤ 6000 * loss.toReal := by
  dsimp only
  intro inWindows inTarget starts ends lossSmall
  let tiles := fun i : Fin m => coveringSquare (a i) (b i) (c i) (s i)
  let tilt := fun i : Fin m => squareTilt (c i) (s i)
  have closed (i : Fin m) : IsClosed (tiles i) := by
    change IsClosed ({p : ℝ × ℝ | |c i * (p.1 - a i) + s i * (p.2 - b i)| ≤ 1 / 2} ∩
      {p : ℝ × ℝ | |c i * (p.2 - b i) - s i * (p.1 - a i)| ≤ 1 / 2})
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  refine clear_strips_control_path_tilt n m w L ij a b c s cover o₁ o₂ e₁ e₂ length unit
    lenNN lengthUpper first last tiles tiles tilt closed inWindows ?_ starts ends lossSmall ?_ ?_
  · intro j t ht
    have allowed := inTarget j t ht
    exact cover.2 _ _ allowed.1.1 allowed.1.2 allowed.2.1 allowed.2.2
  · intro i k _ j t _ inI inK clear
    exact tile_pair_supplies_overlap_charge (a i) (b i) (c i) (s i) (a k) (b k) (c k) (s k)
      (1 / 384) _ (cover.1 i) (cover.1 k) (by norm_num) (by norm_num)
      inI inK (clear i) (clear k)
  · intro len label simple charges pairs p
    exact path_charge_multiplicity_le_square_excess tiles (targetSquare L) len label simple charges pairs p
