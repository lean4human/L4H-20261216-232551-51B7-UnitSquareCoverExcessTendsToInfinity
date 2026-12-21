import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

noncomputable def squareCoverOffset (j : Fin 97) : ℝ :=
  -(3 / 8) + (j.val : ℝ) / 128

private theorem one_near_offset (v : ℝ) {i j : Fin 97}
    (nearI : |v - squareCoverOffset i| < 1 / 256)
    (nearJ : |v - squareCoverOffset j| < 1 / 256) :
    i = j := by
  obtain ⟨loI, hiI⟩ := abs_lt.mp nearI
  obtain ⟨loJ, hiJ⟩ := abs_lt.mp nearJ
  unfold squareCoverOffset at loI hiI loJ hiJ
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · have gap : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt lt
    exfalso
    linarith
  · exact Fin.ext eq
  · have gap : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt gt
    exfalso
    linarith

theorem square_cover_good_offsets {V : Type} (vertices : Finset V) (project : V → ℝ) :
    ∃ good : Finset (Fin 97), good.card + vertices.card ≥ 97 ∧
      ∀ j ∈ good, ∀ v ∈ vertices, 1 / 256 ≤ |project v - squareCoverOffset j| := by
  classical
  let near (v : V) : Finset (Fin 97) :=
    Finset.univ.filter fun j => |project v - squareCoverOffset j| < 1 / 256
  let bad := vertices.biUnion near
  have nearCard (v : V) : (near v).card ≤ 1 := Finset.card_le_one.mpr (by
    intro i memI j memJ
    exact one_near_offset (project v) (Finset.mem_filter.mp memI).2 (Finset.mem_filter.mp memJ).2)
  have badCard : bad.card ≤ vertices.card := by
    calc
      _ ≤ ∑ v ∈ vertices, (near v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ vertices, 1 := Finset.sum_le_sum fun v _ => nearCard v
      _ = _ := by simp
  refine ⟨Finset.univ \ bad, ?_, ?_⟩
  · have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    simp at h
    omega
  · intro j good v vertex
    by_contra! nearV
    have inNear : j ∈ near v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, nearV⟩
    exact (Finset.mem_sdiff.mp good).2 (Finset.mem_biUnion.mpr ⟨v, vertex, inNear⟩)

theorem square_cover_vertex_budget (count : ℕ)
    (area : (count : ℝ) * (Real.pi / 16) ≤
      (17 / 4 + 2 * (1 / 256) + 1) * (3 / 4 + 2 * (1 / 256) + 1) + 1 / 100) :
    count ≤ 47 := by
  by_contra! tooMany
  have countLe : (48 : ℝ) ≤ count := by exact_mod_cast Nat.succ_le_of_lt tooMany
  have enough := mul_le_mul_of_nonneg_right countLe
    (show 0 ≤ Real.pi / 16 by positivity)
  linarith only [area, enough, Real.pi_gt_d2]

theorem square_cover_fifty_clear_offsets {V : Type} (vertices : Finset V)
    (project : V → ℝ)
    (area : (vertices.card : ℝ) * (Real.pi / 16) ≤
      (17 / 4 + 2 * (1 / 256) + 1) * (3 / 4 + 2 * (1 / 256) + 1) + 1 / 100) :
    ∃ good : Finset (Fin 97), 50 ≤ good.card ∧
      ∀ j ∈ good, ∀ v ∈ vertices, 1 / 256 ≤ |project v - squareCoverOffset j| := by
  obtain ⟨good, plenty, clearance⟩ := square_cover_good_offsets vertices project
  have budget := square_cover_vertex_budget vertices.card area
  exact ⟨good, by omega, clearance⟩
