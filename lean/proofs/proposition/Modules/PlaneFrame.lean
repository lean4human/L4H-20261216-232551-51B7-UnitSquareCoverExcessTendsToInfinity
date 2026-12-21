import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory

noncomputable def planeFrame (a b c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c * (p.1 - a) + s * (p.2 - b), c * (p.2 - b) - s * (p.1 - a))

theorem plane_frame_preserves_volume (a b c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (planeFrame a b c s) := by
  let z : ℂ := ⟨c, -s⟩
  have squareNorm : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    change c * c + (-s) * (-s) = 1
    nlinarith
  let circle : Circle := ⟨z, by
    change z ∈ Metric.sphere (0 : ℂ) 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [← Real.sqrt_sq (norm_nonneg z), squareNorm, Real.sqrt_one]⟩
  let translate : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x => -a + x) (fun y => -b + y)
  have translationPreserves : MeasurePreserving translate :=
    (measurePreserving_add_left (volume : Measure ℝ) (-a)).prod
      (measurePreserving_add_left (volume : Measure ℝ) (-b))
  have preserves := Complex.volume_preserving_equiv_real_prod.comp
    ((LinearIsometryEquiv.measurePreserving (rotation circle)).comp
      (Complex.volume_preserving_equiv_real_prod.symm.comp translationPreserves))
  convert preserves using 1
  funext p
  simp only [Function.comp_apply, rotation_apply]
  change planeFrame a b c s p =
    ((z * (⟨-a + p.1, -b + p.2⟩ : ℂ)).re, (z * (⟨-a + p.1, -b + p.2⟩ : ℂ)).im)
  simp only [z, planeFrame, Complex.mul_re, Complex.mul_im]
  congr 1 <;> ring

theorem plane_frame_squared_distance (a b c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (p q : ℝ × ℝ) :
    ((planeFrame a b c s p).1 - (planeFrame a b c s q).1) ^ 2 +
        ((planeFrame a b c s p).2 - (planeFrame a b c s q).2) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  unfold planeFrame
  dsimp only
  linear_combination ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * unit

theorem plane_frame_at_center (a b c s : ℝ) : planeFrame a b c s (a, b) = (0, 0) := by
  simp [planeFrame]


noncomputable def planeFramePoint (a b c s x y : ℝ) : ℝ × ℝ :=
  (a + c * x - s * y, b + s * x + c * y)

theorem plane_frame_point_coordinates (a b c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (x y : ℝ) :
    planeFrame a b c s (planeFramePoint a b c s x y) = (x, y) := by
  unfold planeFrame planeFramePoint
  dsimp only
  ext
  · linear_combination x * unit
  · linear_combination y * unit

theorem plane_frame_point_of_coordinates (a b c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (p : ℝ × ℝ) :
    planeFramePoint a b c s (planeFrame a b c s p).1 (planeFrame a b c s p).2 = p := by
  unfold planeFrame planeFramePoint
  dsimp only
  ext
  · linear_combination (p.1 - a) * unit
  · linear_combination (p.2 - b) * unit
