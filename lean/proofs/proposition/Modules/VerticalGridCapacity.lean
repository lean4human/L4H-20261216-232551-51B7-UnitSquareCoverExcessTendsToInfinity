import VerticalTileSections
import TileDisplacement
import Mathlib.Data.Finset.Max

open MeasureTheory Set
open scoped ENNReal

private theorem slice_endpoints (a b c s x : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (nonempty : (verticalTileSection a b c s x).Nonempty) :
    ∃ mid half : ℝ, 0 ≤ half ∧ insideUnit37327 a b c s x (mid - half) ∧
      insideUnit37327 a b c s x (mid + half) ∧
      (volume (verticalTileSection a b c s x)).toReal = 2 * half := by
  obtain ⟨lo, hi, order, interval⟩ := vertical_tile_section_interval a b c s x unit nonempty
  let mid := (lo + hi) / 2
  let half := (hi - lo) / 2
  refine ⟨mid, half, by dsimp [half]; linarith, ?_, ?_, ?_⟩
  · change mid - half ∈ verticalTileSection a b c s x
    rw [interval, show mid - half = lo by dsimp [mid, half]; ring]
    exact ⟨le_rfl, order⟩
  · change mid + half ∈ verticalTileSection a b c s x
    rw [interval, show mid + half = hi by dsimp [mid, half]; ring]
    exact ⟨order, le_rfl⟩
  · rw [interval, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr order)]
    dsimp [half]
    ring

private theorem vertical_section_volume_finite (a b c s x : ℝ) (unit : c ^ 2 + s ^ 2 = 1) :
    volume (verticalTileSection a b c s x) ≠ ⊤ := by
  by_cases nonempty : (verticalTileSection a b c s x).Nonempty
  · obtain ⟨lo, hi, _, interval⟩ := vertical_tile_section_interval a b c s x unit nonempty
    rw [interval, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  · simp [not_nonempty_iff_eq_empty.mp nonempty]

private theorem reciprocal_max_ge_one (c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1) :
    1 ≤ 1 / max |c| |s| := by
  have pos : 0 < max |c| |s| := by
    by_contra! nonpositive
    have both := max_le_iff.mp nonpositive
    have cz : c = 0 := abs_eq_zero.mp (le_antisymm both.1 (abs_nonneg c))
    have sz : s = 0 := abs_eq_zero.mp (le_antisymm both.2 (abs_nonneg s))
    simp [cz, sz] at unit
  apply (le_div_iff₀ pos).mpr
  rw [one_mul]
  apply max_le
  · have bound : c ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg s]
    simpa using sq_le_sq.mp bound
  · have bound : s ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg c]
    simpa using sq_le_sq.mp bound

theorem sum_of_vertical_sections_of_one_tile_le_capacity
    (n : ℕ) (w a b c s : ℝ) (spacing : 1 < w) (unit : c ^ 2 + s ^ 2 = 1) :
    ∑ j : Fin (n + 1), (volume (verticalTileSection a b c s ((j.val : ℝ) * w))).toReal
      ≤ 1 / max |c| |s| := by
  classical
  let cut (j : Fin (n + 1)) := verticalTileSection a b c s ((j.val : ℝ) * w)
  let len (j : Fin (n + 1)) := (volume (cut j)).toReal
  let hit := Finset.univ.filter fun j : Fin (n + 1) => (cut j).Nonempty
  have sumHit : (∑ j : Fin (n + 1), len j) = ∑ j ∈ hit, len j := by
    unfold hit
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with nonempty
    · rfl
    · simp [len, not_nonempty_iff_eq_empty.mp nonempty]
  change (∑ j : Fin (n + 1), len j) ≤ 1 / max |c| |s|
  rw [sumHit]
  by_cases empty : hit = ∅
  · simp [empty]
  have nonempty : hit.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  let i := hit.min' nonempty
  let j := hit.max' nonempty
  have iMem : i ∈ hit := Finset.min'_mem _ _
  have jMem : j ∈ hit := Finset.max'_mem _ _
  have iHit : (cut i).Nonempty := (Finset.mem_filter.mp iMem).2
  have jHit : (cut j).Nonempty := (Finset.mem_filter.mp jMem).2
  have order : i.val ≤ j.val := Finset.min'_le hit j jMem
  by_cases same : i = j
  · have single : hit = {i} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨iMem, ?_⟩
      intro k member
      have lower : i.val ≤ k.val := Finset.min'_le hit k member
      have upper : k.val ≤ j.val := Finset.le_max' hit k member
      rw [← same] at upper
      exact Fin.ext (by omega)
    rw [single, Finset.sum_singleton]
    exact vertical_tile_section_length_upper a b c s _ unit
  have width : |(j.val : ℝ) * w - (i.val : ℝ) * w| ≤ 2 := by
    obtain ⟨y, fitI⟩ := iHit
    obtain ⟨z, fitJ⟩ := jHit
    exact tile_horizontal_width_at_most_two a b c s _ y _ z unit fitI fitJ
  have atMostOne : j.val ≤ i.val + 1 := by
    by_contra! fail
    have gap : (2 : ℝ) ≤ j.val - (i.val : ℝ) := by
      have base : i.val + 2 ≤ j.val := by omega
      have cast : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast base
      linarith
    have wide := mul_le_mul_of_nonneg_right gap (by linarith : 0 ≤ w)
    linarith [(abs_le.mp width).2]
  have both : hit = {i, j} := by
    apply Finset.Subset.antisymm
    · intro k member
      have lower : i.val ≤ k.val := Finset.min'_le hit k member
      have upper : k.val ≤ j.val := Finset.le_max' hit k member
      have one : k.val = i.val ∨ k.val = j.val := by omega
      rcases one with left | right
      · simp [show k = i from Fin.ext left]
      · simp [show k = j from Fin.ext right]
    · intro k member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl
      · exact iMem
      · exact jMem
  have different : i.val ≠ j.val := fun h => same (Fin.ext h)
  have separation : 1 < (j.val : ℝ) * w - (i.val : ℝ) * w := by
    have oneStep : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val by omega)
    have sep := mul_le_mul_of_nonneg_right oneStep (by linarith : 0 ≤ w)
    linarith
  obtain ⟨midI, halfI, halfINN, lowI, highI, lenI⟩ := slice_endpoints a b c s _ unit iHit
  obtain ⟨midJ, halfJ, halfJNN, lowJ, highJ, lenJ⟩ := slice_endpoints a b c s _ unit jHit
  have two := SquareCover.two_vertical_sections unit separation halfINN halfJNN lowI highI lowJ highJ
  rw [both, Finset.sum_insert (by simpa using same), Finset.sum_singleton]
  change len i + len j ≤ _
  change len i = 2 * halfI at lenI
  change len j = 2 * halfJ at lenJ
  rw [lenI, lenJ]
  have cap := reciprocal_max_ge_one c s unit
  linarith

theorem vertical_line_coverage_length (m : ℕ) (L x : ℝ) (LNN : 0 ≤ L) (x0 : 0 ≤ x) (xL : x ≤ L)
    (a b c s : Fin m → ℝ) (cover : cover37327 m L a b c s) :
    L ≤ ∑ i, (volume (verticalTileSection (a i) (b i) (c i) (s i) x)).toReal := by
  let cut := fun i : Fin m => verticalTileSection (a i) (b i) (c i) (s i) x
  have inclusion : Icc (0 : ℝ) L ⊆ ⋃ i, cut i := by
    intro y hy
    obtain ⟨i, has⟩ := cover.2 x y x0 xL hy.1 hy.2
    exact mem_iUnion.mpr ⟨i, has⟩
  have bound := (measure_mono (μ := volume) inclusion).trans (measure_iUnion_le cut)
  rw [Real.volume_Icc, sub_zero, tsum_fintype] at bound
  have finiteSum : (∑ i, volume (cut i)) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro i _
    exact vertical_section_volume_finite _ _ _ _ _ (cover.1 i)
  have realBound := ENNReal.toReal_mono finiteSum bound
  rw [ENNReal.toReal_ofReal LNN, ENNReal.toReal_sum
    (fun i _ => vertical_section_volume_finite _ _ _ _ _ (cover.1 i))] at realBound
  exact realBound

theorem cover_vertical_grid_capacity (n m : ℕ) (w : ℝ) (spacing : 1 < w)
    (a b c s : Fin m → ℝ) (cover : cover37327 m ((n : ℝ) * w) a b c s) :
    ((n : ℝ) + 1) * ((n : ℝ) * w) ≤ ∑ i, 1 / max |c i| |s i| := by
  have wNN : 0 ≤ w := by linarith
  calc
    _ = ∑ _j : Fin (n + 1), ((n : ℝ) * w) := by
      simp [nsmul_eq_mul, Nat.cast_add]
    _ ≤ ∑ j : Fin (n + 1), ∑ i, (volume (verticalTileSection (a i) (b i) (c i) (s i)
        ((j.val : ℝ) * w))).toReal := by
      apply Finset.sum_le_sum
      intro j _
      have inGrid : (j.val : ℝ) ≤ n := by exact_mod_cast (show j.val ≤ n by omega)
      exact vertical_line_coverage_length m _ _ (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right inGrid wNN) a b c s cover
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => sum_of_vertical_sections_of_one_tile_le_capacity
        n w (a i) (b i) (c i) (s i) spacing (cover.1 i)
