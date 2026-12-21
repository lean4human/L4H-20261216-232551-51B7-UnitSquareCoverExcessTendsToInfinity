import ClosedCoverPath
import SimplePathChargeCount
import OverlapBudget
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith

open Set MeasureTheory
open scoped ENNReal

theorem connected_segment_supplies_charges
    {X I : Type} [TopologicalSpace X] [MeasurableSpace X] [Fintype I]
    (area : Measure X) (segment window : Set X) (connected : IsPreconnected segment)
    (tiles : I → Set X) (chargedSets : I → Set X) (tilt : I → ℝ) (closed : ∀ i, IsClosed (tiles i))
    (covered : segment ⊆ ⋃ i, tiles i)
    (first last : I) (meetsFirst : (segment ∩ tiles first).Nonempty)
    (meetsLast : (segment ∩ tiles last).Nonempty)
    (factor : ℝ) (nonnegative : 0 ≤ factor)
    (chargesAvailable : ∀ i j, i ≠ j → ∀ p ∈ segment, p ∈ tiles i → p ∈ tiles j →
      ∃ charge : Set X, MeasurableSet charge ∧ charge ⊆ window ∧
        charge ⊆ chargedSets i ∩ chargedSets j ∧
        ENNReal.ofReal (factor * |tilt i - tilt j|) ≤ area charge) :
    ∃ (length : ℕ) (label : ℕ → I) (charges : Fin length → Set X),
      Set.InjOn label (Icc 0 length) ∧
      (∀ j, MeasurableSet (charges j)) ∧
      (∀ j, charges j ⊆ window) ∧
      (∀ j : Fin length, charges j ⊆ chargedSets (label j.val) ∩ chargedSets (label (j.val + 1))) ∧
      ENNReal.ofReal (factor * |tilt first - tilt last|) ≤ ∑ j, area (charges j) := by
  classical
  obtain ⟨path, simple⟩ := closed_cover_supplies_simple_path segment connected tiles closed
    covered first last meetsFirst meetsLast
  let label := path.getVert
  have pathInj : Set.InjOn label (Icc 0 path.length) :=
    fun i hi j hj equal => simple.getVert_injOn hi.2 hj.2 equal
  have existsCharge (k : Fin path.length) :
      ∃ charge : Set X, MeasurableSet charge ∧ charge ⊆ window ∧
        charge ⊆ chargedSets (label k.val) ∩ chargedSets (label (k.val + 1)) ∧
        ENNReal.ofReal (factor * |tilt (label k.val) - tilt (label (k.val + 1))|) ≤ area charge := by
    obtain ⟨distinct, p, inSegment, inFirst, inSecond⟩ := path.adj_getVert_succ k.isLt
    exact chargesAvailable _ _ distinct p inSegment inFirst inSecond
  choose charges measurable localWindow both lower using existsCharge
  refine ⟨path.length, label, charges, pathInj, measurable, localWindow, both, ?_⟩
  have variation := tilt_change_le_total_path_variation (tilt ∘ label) path.length
  change |tilt (path.getVert path.length) - tilt (path.getVert 0)| ≤ _ at variation
  rw [path.getVert_length, path.getVert_zero] at variation
  have swapped : |tilt first - tilt last| = |tilt last - tilt first| := abs_sub_comm _ _
  rw [swapped]
  calc
    _ ≤ ENNReal.ofReal (factor * ∑ j ∈ Finset.range path.length,
        |tilt (label (j + 1)) - tilt (label j)|) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left variation nonnegative)
    _ = ∑ j : Fin path.length,
        ENNReal.ofReal (factor * |tilt (label j.val) - tilt (label (j.val + 1))|) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg nonnegative (abs_nonneg _))]
      have reorder (j : ℕ) :
          |tilt (label (j + 1)) - tilt (label j)| = |tilt (label j) - tilt (label (j + 1))| :=
        abs_sub_comm _ _
      simp_rw [reorder]
      exact (Fin.sum_univ_eq_sum_range _ _).symm
    _ ≤ _ := Finset.sum_le_sum fun j _ => lower j
