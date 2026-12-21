import SquareGrid
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set

theorem tilt_bound_along_strip {I : Type} (n : ℕ) (nonempty : 0 < n)
    (hits : Fin n → I → Prop) (tilt : I → ℝ) (cost : Fin n → ℝ)
    (nonnegative : ∀ k, 0 ≤ cost k)
    (initial : ∀ i, hits ⟨0, nonempty⟩ i → tilt i ≤ cost ⟨0, nonempty⟩)
    (shared : ∀ k : ℕ, ∀ hk : k + 1 < n,
      ∃ i, hits ⟨k, by omega⟩ i ∧ hits ⟨k + 1, hk⟩ i)
    (localBound : ∀ k i j, hits k i → hits k j → |tilt i - tilt j| ≤ cost k)
    (k : Fin n) (i : I) (hit : hits k i) :
    tilt i ≤ ∑ j, cost j := by
  classical
  let costAt (j : ℕ) : ℝ := if h : j < n then cost ⟨j, h⟩ else 0
  have accumulates (j : ℕ) : ∀ hj : j < n, ∀ t, hits ⟨j, hj⟩ t →
      tilt t ≤ ∑ l ∈ Finset.range (j + 1), costAt l := by
    induction j with
    | zero =>
      intro hj t ht
      simpa [costAt, nonempty] using initial t ht
    | succ j ih =>
      intro hj t ht
      obtain ⟨middle, here, there⟩ := shared j hj
      have prior := ih (by omega) middle here
      have gap := (abs_le.mp (localBound ⟨j + 1, hj⟩ t middle ht there)).2
      rw [Finset.sum_range_succ]
      simp only [costAt, dite_eq_left hj]
      linarith
  refine (accumulates k.val k.isLt i hit).trans ?_
  have nonnegativeAt {j : ℕ} (hj : j < n) : 0 ≤ costAt j := by
    simpa [costAt, hj] using nonnegative ⟨j, hj⟩
  have subset : Finset.range (k.val + 1) ⊆ Finset.range n :=
    Finset.range_mono (by omega)
  have increasing := Finset.sum_le_sum_of_subset_of_nonneg subset
    (fun j hj _ => nonnegativeAt (Finset.mem_range.mp hj))
  refine increasing.trans (le_of_eq ?_)
  have equalSums : (∑ j : Fin n, cost j) = ∑ j : Fin n, costAt j.val := by
    simp [costAt]
  rw [equalSums, Fin.sum_univ_eq_sum_range]

theorem square_grid_neighbors_share_a_covering_tile (n m : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (a b c s : Fin m → ℝ) (cover : cover37327 m ((n : ℝ) * w) a b c s)
    (k : ℕ) (hk : k + 1 < n) (j : Fin n) :
    ∃ t : Fin m,
      (coveringSquare (a t) (b t) (c t) (s t) ∩ squareGridCell w 0 (⟨k, by omega⟩, j)).Nonempty ∧
      (coveringSquare (a t) (b t) (c t) (s t) ∩ squareGridCell w 0 (⟨k + 1, hk⟩, j)).Nonempty := by
  let p : ℝ × ℝ := (((k : ℝ) + 1) * w, (j.val : ℝ) * w)
  have kBound : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
  have jBound : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
  obtain ⟨t, membership⟩ := cover.2 p.1 p.2 (by dsimp [p]; positivity)
    (mul_le_mul_of_nonneg_right kBound hw) (by dsimp [p]; positivity)
    (mul_le_mul_of_nonneg_right jBound hw)
  have tile : p ∈ coveringSquare (a t) (b t) (c t) (s t) := membership
  have jInterval : p.2 ∈ gridInterval w 0 j := by
    change (j.val : ℝ) * w - 0 ≤ (j.val : ℝ) * w ∧
      (j.val : ℝ) * w ≤ ((j.val : ℝ) + 1) * w + 0
    constructor <;> nlinarith
  refine ⟨t, ⟨p, tile, ?_, jInterval⟩, ⟨p, tile, ?_, jInterval⟩⟩
  · change (k : ℝ) * w - 0 ≤ p.1 ∧ p.1 ≤ ((k : ℝ) + 1) * w + 0
    dsimp [p]
    constructor <;> nlinarith
  · change ((k + 1 : ℕ) : ℝ) * w - 0 ≤ p.1 ∧
      p.1 ≤ (((k + 1 : ℕ) : ℝ) + 1) * w + 0
    dsimp [p]
    push_cast
    constructor <;> nlinarith
