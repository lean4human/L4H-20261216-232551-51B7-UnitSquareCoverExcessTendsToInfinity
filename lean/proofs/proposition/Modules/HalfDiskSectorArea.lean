import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal

private theorem radial_integral (R : ℝ) (nonnegative : 0 ≤ R) :
    (∫⁻ r in Ioc 0 R, ENNReal.ofReal r) = ENNReal.ofReal (R ^ 2 / 2) := by
  have integrable : IntegrableOn (fun r : ℝ => r) (Ioc 0 R) :=
    (continuous_id.intervalIntegrable (μ := volume) 0 R).1
  have positive : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] (fun r : ℝ => r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hr.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal integrable positive,
    ← intervalIntegral.integral_of_le nonnegative, integral_id]
  ring_nf

theorem polar_sector_area (R β : ℝ) (nonnegative : 0 ≤ R) (angle : β ≤ Real.pi) :
    volume (polarCoord.symm '' (Ioc 0 R ×ˢ Ioo 0 β)) =
      ENNReal.ofReal (R ^ 2 / 2 * max β 0) := by
  let region := Ioc (0 : ℝ) R ×ˢ Ioo (0 : ℝ) β
  have contained : region ⊆ polarCoord.target := by
    rintro ⟨r, t⟩ ⟨radial, angular⟩
    exact ⟨radial.1, (neg_lt_zero.mpr Real.pi_pos).trans angular.1, angular.2.trans_le angle⟩
  change volume (polarCoord.symm '' region) = _
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume
    (measurableSet_Ioc.prod measurableSet_Ioo)
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono contained)]
  simp only [det_fderivPolarCoordSymm]
  have bare : (∫⁻ p in region, ENNReal.ofReal |(p : ℝ × ℝ).1|) =
      ∫⁻ p in region, ENNReal.ofReal (p : ℝ × ℝ).1 := by
    apply setLIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
    intro p hp
    simp only [abs_of_pos hp.1.1]
  rw [bare]
  change (∫⁻ p in Ioc (0 : ℝ) R ×ˢ Ioo (0 : ℝ) β, ENNReal.ofReal (p : ℝ × ℝ).1
      ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  rw [lintegral_mul_const _ (by fun_prop), radial_integral R nonnegative]
  by_cases positive : 0 ≤ β
  · rw [max_eq_left positive, ENNReal.ofReal_mul (by positivity)]
  · have negative := le_of_not_ge positive
    simp [max_eq_right negative, ENNReal.ofReal_of_nonpos negative]

def normalizedHalfDiskOverlap (R β : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 ∧ 0 ≤ p.2 ∧
    0 ≤ Real.sin β * p.1 - Real.cos β * p.2}

theorem normalized_half_disk_overlap_area (R β : ℝ)
    (radius : 0 ≤ R) (angleLow : 0 ≤ β) (angleHigh : β ≤ Real.pi) :
    ENNReal.ofReal (R ^ 2 * β / 2) ≤ volume (normalizedHalfDiskOverlap R β) := by
  have h : polarCoord.symm '' (Ioc 0 R ×ˢ Ioo 0 β) ⊆ normalizedHalfDiskOverlap R β := by
    rintro p ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ R ^ 2 ∧
      0 ≤ r * Real.sin θ ∧
      0 ≤ Real.sin β * (r * Real.cos θ) - Real.cos β * (r * Real.sin θ)
    have rs : r ^ 2 ≤ R ^ 2 := by
      exact pow_le_pow_left₀ hr.1.le hr.2 2
    constructor
    · calc
        _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
        _ ≤ _ := rs
    constructor
    · exact mul_nonneg hr.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
        (hθ.2.le.trans angleHigh))
    · calc
        0 ≤ r * Real.sin (β - θ) :=
          mul_nonneg hr.1.le (Real.sin_nonneg_of_nonneg_of_le_pi
            (sub_nonneg.mpr hθ.2.le) (by linarith [hθ.1]))
        _ = _ := by rw [Real.sin_sub]; ring
  have bound := measure_mono (μ := volume) h
  rw [polar_sector_area R β radius angleHigh, max_eq_left angleLow] at bound
  convert bound using 2; ring


def halfDiskOverlap (R a b c d : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 ∧ 0 ≤ a * p.1 + b * p.2 ∧ 0 ≤ c * p.1 + d * p.2}

theorem half_disk_overlap_area (R a b c d : ℝ) (radius : 0 ≤ R)
    (unitFirst : a ^ 2 + b ^ 2 = 1) (unitSecond : c ^ 2 + d ^ 2 = 1) :
    ENNReal.ofReal (R ^ 2 * Real.arccos (-(a * c + b * d)) / 2) ≤
      volume (halfDiskOverlap R a b c d) := by
  let e := a * c + b * d
  let f := b * c - a * d
  have axes : f ^ 2 + e ^ 2 = 1 := by
    calc
      _ = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by unfold e f; ring
      _ = 1 := by rw [unitFirst, unitSecond, one_mul]
  have absE : |e| ≤ 1 := by
    by_contra! bad
    have pos := mul_pos (sub_pos.mpr bad) (show 0 < |e| + 1 by linarith)
    nlinarith [sq_abs e, sq_nonneg f]
  let β := Real.arccos (-e)
  have angleLow : 0 ≤ β := Real.arccos_nonneg _
  have angleHigh : β ≤ Real.pi := Real.arccos_le_pi _
  have cosine : Real.cos β = -e := by
    obtain ⟨lo, hi⟩ := abs_le.mp absE
    exact Real.cos_arccos (by linarith) (by linarith)
  have sine : Real.sin β = |f| := by
    unfold β
    rw [Real.sin_arccos, neg_sq, show 1 - e ^ 2 = f ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  let σ : ℝ := if 0 ≤ f then 1 else -1
  have σSq : σ ^ 2 = 1 := by unfold σ; split <;> norm_num
  have sign : σ * f = |f| := by
    by_cases h : 0 ≤ f
    · simp [σ, h, abs_of_nonneg h]
    · simp [σ, h, abs_of_neg (lt_of_not_ge h)]
  let z : ℂ := ⟨b, -a⟩
  have squareNorm : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    change b * b + (-a) * (-a) = 1
    nlinarith
  let circle : Circle := ⟨z, by
    change z ∈ Metric.sphere (0 : ℂ) 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [← Real.sqrt_sq (norm_nonneg z), squareNorm, Real.sqrt_one]⟩
  let reflection : ℝ ≃ᵐ ℝ :=
    if 0 ≤ f then MeasurableEquiv.refl ℝ
    else (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toMeasurableEquiv
  have reflectionMeasure : MeasurePreserving reflection := by
    by_cases h : 0 ≤ f
    · rw [show reflection = MeasurableEquiv.refl ℝ by simp [reflection, h]]
      change MeasurePreserving (id : ℝ → ℝ)
      exact MeasurePreserving.id _
    · simpa [reflection, h] using (LinearIsometryEquiv.measurePreserving
        (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ))
  have reflectionValue (x : ℝ) : reflection x = σ * x := by
    by_cases h : 0 ≤ f <;> simp [reflection, σ, h]
  let transformation : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (reflection.prodCongr (MeasurableEquiv.refl ℝ)).trans
      (Complex.measurableEquivRealProd.symm.trans
        ((rotation circle).toMeasurableEquiv.trans Complex.measurableEquivRealProd))
  have preserve : MeasurePreserving transformation :=
    (reflectionMeasure.prod (MeasurePreserving.id _)).trans
      (Complex.volume_preserving_equiv_real_prod.symm.trans
        ((LinearIsometryEquiv.measurePreserving (rotation circle)).trans
          Complex.volume_preserving_equiv_real_prod))
  have formula (p : ℝ × ℝ) :
      transformation p = (b * (σ * p.1) + a * p.2, b * p.2 - a * (σ * p.1)) := by
    change (Complex.measurableEquivRealProd (rotation circle
      (Complex.measurableEquivRealProd.symm (reflection p.1, p.2)))) = _
    rw [reflectionValue, rotation_apply]
    change ((z * (⟨σ * p.1, p.2⟩ : ℂ)).re, (z * (⟨σ * p.1, p.2⟩ : ℂ)).im) = _
    simp only [z, Complex.mul_re, Complex.mul_im]
    congr 1 <;> ring
  have included :
      normalizedHalfDiskOverlap R β ⊆ transformation ⁻¹' halfDiskOverlap R a b c d := by
    intro p input
    obtain ⟨inDisk, first, second⟩ := input
    change transformation p ∈ halfDiskOverlap R a b c d
    rw [formula]
    change (b * (σ * p.1) + a * p.2) ^ 2 + (b * p.2 - a * (σ * p.1)) ^ 2 ≤ R ^ 2 ∧
      0 ≤ a * (b * (σ * p.1) + a * p.2) + b * (b * p.2 - a * (σ * p.1)) ∧
      0 ≤ c * (b * (σ * p.1) + a * p.2) + d * (b * p.2 - a * (σ * p.1))
    constructor
    · calc
        _ = (a ^ 2 + b ^ 2) * (σ ^ 2 * p.1 ^ 2 + p.2 ^ 2) := by ring
        _ = p.1 ^ 2 + p.2 ^ 2 := by rw [unitFirst, σSq, one_mul, one_mul]
        _ ≤ R ^ 2 := inDisk
    constructor
    · calc
        0 ≤ p.2 := first
        _ = (a ^ 2 + b ^ 2) * p.2 := by rw [unitFirst, one_mul]
        _ = _ := by ring
    · calc
        0 ≤ Real.sin β * p.1 - Real.cos β * p.2 := second
        _ = (σ * f) * p.1 + e * p.2 := by rw [sine, cosine, sign]; ring
        _ = _ := by unfold e f; ring
  have measurable : MeasurableSet (halfDiskOverlap R a b c d) := by
    apply IsClosed.measurableSet
    change IsClosed ({p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} ∩
      ({p : ℝ × ℝ | 0 ≤ a * p.1 + b * p.2} ∩ {p : ℝ × ℝ | 0 ≤ c * p.1 + d * p.2}))
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  calc
    _ = ENNReal.ofReal (R ^ 2 * β / 2) := rfl
    _ ≤ volume (normalizedHalfDiskOverlap R β) := normalized_half_disk_overlap_area R β radius angleLow angleHigh
    _ ≤ volume (transformation ⁻¹' halfDiskOverlap R a b c d) := measure_mono included
    _ = volume (halfDiskOverlap R a b c d) := preserve.measure_preimage measurable.nullMeasurableSet
