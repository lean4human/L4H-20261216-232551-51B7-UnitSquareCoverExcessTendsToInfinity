import OverlapBudget
import Mathlib.Data.Fintype.Sigma
import Mathlib.Basic.ENNReal.BigOperators

open MeasureTheory Set
open scoped ENNReal

theorem disjoint_segment_charges_control_tilt
    {X I J : Type} [MeasurableSpace X] [Fintype I] [Fintype J]
    (area : Measure X) (tiles : I → Set X) (target window : Set X)
    (windowMeas : MeasurableSet window)
    (finiteExcess : excessMeasure area tiles target window ≠ ⊤)
    (groups : J → Set X) (disjoint : Pairwise (fun i j => Disjoint (groups i) (groups j)))
    (K : J → Type) [∀ j, Fintype (K j)] (charged : ∀ j, K j → Set X)
    (measurable : ∀ j k, MeasurableSet (charged j k))
    (inside : ∀ j k, charged j k ⊆ groups j ∩ window)
    (pointwise : ∀ j p, p ∈ window → coverageMultiplicity (charged j) p ≤ excessDensity tiles target p)
    (enough : 50 ≤ Fintype.card J) (tiltChange : ℝ) (changeNN : 0 ≤ tiltChange)
    (each : ∀ j, ENNReal.ofReal ((1 / 384 : ℝ) ^ 2 / 2 * tiltChange) ≤ ∑ k, area (charged j k)) :
   tiltChange ≤ 6000 * (excessMeasure area tiles target window).toReal := by
  classical
  let total : (Σ j : J, K j) → Set X := fun label => charged label.1 label.2
  have totalMultiplicity (p : X) :
      coverageMultiplicity total p = ∑ j, coverageMultiplicity (charged j) p := by
    unfold coverageMultiplicity
    exact Fintype.sum_sigma _
  have noCharge (p : X) (j : J) (notHere : p ∉ groups j) :
      coverageMultiplicity (charged j) p = 0 := by
    unfold coverageMultiplicity
    apply Finset.sum_eq_zero
    intro k _
    have no : p ∉ charged j k := fun h => notHere (inside j k h).1
    simp [regionIndicator, no]
  have allPointwise (p : X) (pWindow : p ∈ window) :
      coverageMultiplicity total p ≤ excessDensity tiles target p := by
    rw [totalMultiplicity]
    by_cases inSome : ∃ j, p ∈ groups j
    · obtain ⟨j, hj⟩ := inSome
      rw [Finset.sum_eq_single j]
      · exact pointwise j p pWindow
      · intro other _ different
        apply noCharge
        intro inOther
        exact (Set.disjoint_left.mp (disjoint different)) inOther hj
      · simp
    · have zero : (∑ j, coverageMultiplicity (charged j) p) = 0 :=
        Finset.sum_eq_zero fun j _ => noCharge p j (fun here => inSome ⟨j, here⟩)
      rw [zero]
      exact bot_le
  have upper := overlap_charges_le_local_excess area tiles target window total windowMeas
    (fun label => measurable label.1 label.2)
    (fun label p hp => (inside label.1 label.2 hp).2) allPointwise
  change (∑ label : Σ j : J, K j, area (charged label.1 label.2)) ≤ _ at upper
  rw [Fintype.sum_sigma] at upper
  let charge := ENNReal.ofReal ((1 / 384 : ℝ) ^ 2 / 2 * tiltChange)
  have totalLower : (Fintype.card J : ℝ≥0∞) * charge ≤ excessMeasure area tiles target window := by
    calc
      _ = ∑ _j : J, charge := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ j, ∑ k, area (charged j k) := Finset.sum_le_sum fun j _ => each j
      _ ≤ _ := upper
  have fiftyLower : (50 : ℝ≥0∞) * charge ≤ excessMeasure area tiles target window := by
    have cardLower : (50 : ℝ≥0∞) ≤ Fintype.card J := by exact_mod_cast enough
    exact (show (50 : ℝ≥0∞) * charge ≤ _ by gcongr).trans totalLower
  have realLower := ENNReal.toReal_mono finiteExcess fiftyLower
  rw [ENNReal.toReal_mul] at realLower
  dsimp [charge] at realLower
  rw [ENNReal.toReal_ofReal (by positivity)] at realLower
  norm_num at realLower
  exact real_budget_from_fifty_segments tiltChange _ changeNN (by linarith)
