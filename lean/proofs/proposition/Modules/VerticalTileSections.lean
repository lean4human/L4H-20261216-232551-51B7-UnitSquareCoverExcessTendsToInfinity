import CoverArea
import GridSectionsPR3
import Mathlib.Topology.Order.Monotone

open MeasureTheory Set
open scoped ENNReal

def verticalTileSection (a b c s x : ℝ) : Set ℝ :=
  {y | insideUnit37327 a b c s x y}

theorem vertical_tile_section_closed (a b c s x : ℝ) :
    IsClosed (verticalTileSection a b c s x) := by
  change IsClosed ({y : ℝ | |c * (x - a) + s * (y - b)| ≤ 1 / 2} ∩
    {y : ℝ | |c * (y - b) - s * (x - a)| ≤ 1 / 2})
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

private theorem unit_coordinate_abs_le_one (c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1) :
    |c| ≤ 1 ∧ |s| ≤ 1 := by
  have cSq : c ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg s]
  have sSq : s ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg c]
  exact ⟨by simpa using sq_le_sq.mp cSq, by simpa using sq_le_sq.mp sSq⟩

private theorem vertical_tile_section_bounded (a b c s x : ℝ) (unit : c ^ 2 + s ^ 2 = 1) :
    verticalTileSection a b c s x ⊆ Icc (b - 1) (b + 1) := by
  intro y inside
  change insideUnit37327 a b c s x y at inside
  obtain ⟨hc, hs⟩ := unit_coordinate_abs_le_one c s unit
  set u := c * (x - a) + s * (y - b)
  set v := c * (y - b) - s * (x - a)
  have uBound : |u| ≤ 1 / 2 := inside.1
  have vBound : |v| ≤ 1 / 2 := inside.2
  have eq : s * u + c * v = y - b := by
    unfold u v
    linear_combination (y - b) * unit
  have triangle := abs_add_le (s * u) (c * v)
  rw [eq, abs_mul, abs_mul] at triangle
  have uTerm := mul_le_mul hs uBound (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 1)
  have vTerm := mul_le_mul hc vBound (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨lo, hi⟩ := abs_le.mp (show |y - b| ≤ 1 by linarith)
  exact ⟨by linarith, by linarith⟩

private theorem convex_combination_half_bounds (l r fraction : ℝ) (lo : 0 ≤ fraction) (hi : fraction ≤ 1)
    (left : |l| ≤ 1 / 2) (right : |r| ≤ 1 / 2) :
    |(1 - fraction) * l + fraction * r| ≤ 1 / 2 := by
  have triangle := abs_add_le ((1 - fraction) * l) (fraction * r)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hi), abs_of_nonneg lo] at triangle
  have first := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hi)
  have second := mul_le_mul_of_nonneg_left right lo
  linarith

theorem vertical_tile_section_interval (a b c s x : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (nonempty : (verticalTileSection a b c s x).Nonempty) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ verticalTileSection a b c s x = Icc lo hi := by
  let S := verticalTileSection a b c s x
  have bounded := vertical_tile_section_bounded a b c s x unit
  have below : BddBelow S := ⟨b - 1, fun _ h => (bounded h).1⟩
  have above : BddAbove S := ⟨b + 1, fun _ h => (bounded h).2⟩
  have minIn := (vertical_tile_section_closed a b c s x).csInf_mem nonempty below
  have maxIn := (vertical_tile_section_closed a b c s x).csSup_mem nonempty above
  refine ⟨sInf S, sSup S, csInf_le below maxIn, ?_⟩
  apply Subset.antisymm
  · intro y member
    exact ⟨csInf_le below member, le_csSup above member⟩
  · intro y inRange
    have lo := inRange.1
    have hi := inRange.2
    by_cases equal : sInf S = sSup S
    · have same : y = sInf S := by linarith
      simpa only [same] using minIn
    · have span : 0 < sSup S - sInf S := by
        have order : sInf S ≤ sSup S := csInf_le below maxIn
        exact sub_pos.mpr (lt_of_le_of_ne order equal)
      let fraction := (y - sInf S) / (sSup S - sInf S)
      have fractionmin : 0 ≤ fraction := div_nonneg (sub_nonneg.mpr lo) span.le
      have fractionmax : fraction ≤ 1 := (div_le_iff₀ span).mpr (by linarith)
      have combination : y = (1 - fraction) * sInf S + fraction * sSup S := by
        have ratio := div_mul_cancel₀ (y - sInf S) span.ne'
        change fraction * (sSup S - sInf S) = y - sInf S at ratio
        linarith
      change insideUnit37327 a b c s x (sInf S) at minIn
      change insideUnit37327 a b c s x (sSup S) at maxIn
      change insideUnit37327 a b c s x y
      unfold insideUnit37327
      constructor
      · convert convex_combination_half_bounds _ _ fraction fractionmin fractionmax minIn.1 maxIn.1 using 2
        rw [combination]
        ring
      · convert convex_combination_half_bounds _ _ fraction fractionmin fractionmax minIn.2 maxIn.2 using 2
        rw [combination]
        ring

theorem vertical_tile_section_length_upper
    (a b c s x : ℝ) (unit : c ^ 2 + s ^ 2 = 1) :
    (volume (verticalTileSection a b c s x)).toReal ≤ 1 / max |c| |s| := by
  have maxPos : 0 < max |c| |s| := by
    by_contra! noPositive
    have both := max_le_iff.mp noPositive
    have cz : c = 0 := abs_eq_zero.mp (le_antisymm both.1 (abs_nonneg c))
    have sz : s = 0 := abs_eq_zero.mp (le_antisymm both.2 (abs_nonneg s))
    simp [cz, sz] at unit
  by_cases nonempty : (verticalTileSection a b c s x).Nonempty
  · obtain ⟨lo, hi, order, interval⟩ := vertical_tile_section_interval a b c s x unit nonempty
    have loInside : insideUnit37327 a b c s x lo :=
      show lo ∈ verticalTileSection a b c s x by rw [interval]; exact ⟨le_rfl, order⟩
    have hiInside : insideUnit37327 a b c s x hi :=
      show hi ∈ verticalTileSection a b c s x by rw [interval]; exact ⟨order, le_rfl⟩
    let mid := (lo + hi) / 2
    let half := (hi - lo) / 2
    have halfNN : 0 ≤ half := by dsimp [half]; linarith
    have low : mid - half = lo := by dsimp [mid, half]; ring
    have high : mid + half = hi := by dsimp [mid, half]; ring
    have bounds := SquareCover.one_vertical_section (a := a) (b := b) (c := c) (s := s)
      (x := x) (y := mid) halfNN (by simpa [low] using loInside) (by simpa [high] using hiInside)
    rw [interval, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr order)]
    apply (le_div_iff₀ maxPos).mpr
    have span : 2 * half = hi - lo := by dsimp [half]; ring
    simpa [span, mul_comm] using bounds
  · rw [not_nonempty_iff_eq_empty.mp nonempty, measure_empty, ENNReal.toReal_zero]
    positivity
