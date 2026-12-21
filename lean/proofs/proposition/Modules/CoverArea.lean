import Target
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal

def coveringSquare (a b c s : ℝ) : Set (ℝ × ℝ) :=
  {p | insideUnit37327 a b c s p.1 p.2}

def targetSquare (L : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 L ×ˢ Icc 0 L

theorem measurableSet_coveringSquare (a b c s : ℝ) : MeasurableSet (coveringSquare a b c s) := by
  apply IsClosed.measurableSet
  change IsClosed
    ({p : ℝ × ℝ | |c * (p.1 - a) + s * (p.2 - b)| ≤ 1 / 2} ∩
      {p : ℝ × ℝ | |c * (p.2 - b) - s * (p.1 - a)| ≤ 1 / 2})
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

theorem unit_covering_square_volume (a b c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1) :
    volume (coveringSquare a b c s) = 1 := by
  let z : ℂ := ⟨c, -s⟩
  have squareNorm : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    change c * c + (-s) * (-s) = 1
    nlinarith
  let circle : Circle := ⟨z, by
    change z ∈ Metric.sphere (0 : ℂ) 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [← Real.sqrt_sq (norm_nonneg z), squareNorm, Real.sqrt_one]⟩
  let translate : ℝ × ℝ → ℝ × ℝ := fun p => p - (a, b)
  let normal : ℝ × ℝ → ℝ × ℝ := fun p =>
    Complex.measurableEquivRealProd (rotation circle (Complex.measurableEquivRealProd.symm (translate p)))
  have translationPreserves : MeasurePreserving translate := by
    have same : translate = Prod.map (fun x : ℝ => -a + x) (fun y : ℝ => -b + y) := by
      funext p
      ext <;> simp [translate, sub_eq_add_neg, add_comm]
    rw [same]
    exact (measurePreserving_add_left (volume : Measure ℝ) (-a)).prod
      (measurePreserving_add_left (volume : Measure ℝ) (-b))
  have preserves : MeasurePreserving normal :=
    Complex.volume_preserving_equiv_real_prod.comp
      ((LinearIsometryEquiv.measurePreserving (rotation circle)).comp
        (Complex.volume_preserving_equiv_real_prod.symm.comp translationPreserves))
  let box : Set (ℝ × ℝ) := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)
  have preimage : coveringSquare a b c s = normal ⁻¹' box := by
    ext p
    change insideUnit37327 a b c s p.1 p.2 ↔
      Complex.measurableEquivRealProd (rotation circle (Complex.measurableEquivRealProd.symm (p - (a, b)))) ∈ box
    rw [rotation_apply]
    change (|c * (p.1 - a) + s * (p.2 - b)| ≤ 1 / 2 ∧
      |c * (p.2 - b) - s * (p.1 - a)| ≤ 1 / 2) ↔
      ((z * (⟨p.1 - a, p.2 - b⟩ : ℂ)).re, (z * (⟨p.1 - a, p.2 - b⟩ : ℂ)).im) ∈ box
    simp only [z, box, Complex.mul_re, Complex.mul_im, neg_mul, sub_neg_eq_add,
      prodMk_mem_set_prod_eq, mem_Icc, abs_le]
    rw [show c * (p.2 - b) - s * (p.1 - a) =
      c * (p.2 - b) + -(s * (p.1 - a)) by ring]
  rw [preimage, preserves.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume) (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) = 1
  rw [Measure.prod_prod, Real.volume_Icc]
  norm_num

theorem target_square_volume (L : ℝ) (nonnegative : 0 ≤ L) :
    volume (targetSquare L) = ENNReal.ofReal (L ^ 2) := by
  change (volume.prod volume) (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) = _
  rw [Measure.prod_prod, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul nonnegative, pow_two]

theorem area_bound_of_cover (m : ℕ) (L : ℝ) (nonnegative : 0 ≤ L)
    (a b c s : Fin m → ℝ) (cover : cover37327 m L a b c s) :
    L ^ 2 ≤ m := by
  have subset : targetSquare L ⊆ ⋃ i, coveringSquare (a i) (b i) (c i) (s i) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨i, inside⟩ := cover.2 x y hx.1 hx.2 hy.1 hy.2
    exact mem_iUnion.mpr ⟨i, inside⟩
  have measureBound : volume (targetSquare L) ≤ (m : ℝ≥0∞) := calc
    _ ≤ volume (⋃ i, coveringSquare (a i) (b i) (c i) (s i)) := measure_mono subset
    _ ≤ ∑' i, volume (coveringSquare (a i) (b i) (c i) (s i)) := measure_iUnion_le _
    _ = _ := by simp [unit_covering_square_volume, cover.1, tsum_fintype]
  rw [target_square_volume L nonnegative, ← ENNReal.ofReal_natCast] at measureBound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp measureBound
