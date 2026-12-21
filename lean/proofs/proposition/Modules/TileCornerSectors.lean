import CoverArea
import PlaneFrame
import HalfDiskSectorArea
import Mathlib.Tactic.NormNum

open Set MeasureTheory
open scoped ENNReal

private def positiveQuarterDisk : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 4}

private theorem measurable_quarter_disk : MeasurableSet positiveQuarterDisk := by
  change MeasurableSet ({p : ℝ × ℝ | (0 : ℝ) < p.1} ∩
    ({p : ℝ × ℝ | (0 : ℝ) < p.2} ∩ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 4}))
  exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.inter
      (isClosed_le (by fun_prop) (by fun_prop)).measurableSet)

private theorem quarter_disk_area_lower :
    ENNReal.ofReal (Real.pi / 16) ≤ volume positiveQuarterDisk := by
  have inside : polarCoord.symm '' (Ioc (0 : ℝ) (1 / 2) ×ˢ Ioo 0 (Real.pi / 2)) ⊆
      positiveQuarterDisk := by
    rintro p ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    change 0 < r * Real.cos θ ∧ 0 < r * Real.sin θ ∧
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ 1 / 4
    have cosPos := Real.cos_pos_of_mem_Ioo
      (show θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    have sinPos := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    refine ⟨mul_pos hr.1 cosPos, mul_pos hr.1 sinPos, ?_⟩
    have rr := pow_le_pow_left₀ hr.1.le hr.2 2
    calc
      _ = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      _ ≤ _ := by norm_num at rr ⊢; exact rr
  have bound := measure_mono (μ := volume) inside
  rw [polar_sector_area (1 / 2) (Real.pi / 2) (by norm_num) (by linarith [Real.pi_pos]),
    max_eq_left (by positivity)] at bound
  convert bound using 2; ring

private noncomputable def cornerSign (b : Bool) : ℝ := if b then 1 else -1

private theorem corner_sign_sq (b : Bool) : cornerSign b ^ 2 = 1 := by
  cases b <;> norm_num [cornerSign]

noncomputable def tileCorner (a b c s : ℝ) (corner : Bool × Bool) : ℝ × ℝ :=
  let x := cornerSign corner.1 / 2
  let y := cornerSign corner.2 / 2
  (a + c * x - s * y, b + s * x + c * y)

private noncomputable def cornerCoordinates (corner : Bool × Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 - cornerSign corner.1 * p.1, 1 / 2 - cornerSign corner.2 * p.2)

private theorem corner_coordinates_preserve_volume (corner : Bool × Bool) :
    MeasurePreserving (cornerCoordinates corner) := by
  have coordinate (side : Bool) : MeasurePreserving (fun x : ℝ => 1 / 2 - cornerSign side * x) := by
    cases side
    · convert measurePreserving_add_left (volume : Measure ℝ) (1 / 2) using 1
      funext x
      simp [cornerSign]
    · have h := (measurePreserving_add_left (volume : Measure ℝ) (1 / 2)).comp
          (LinearIsometryEquiv.measurePreserving (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ))
      convert h using 1
      funext x
      simp [cornerSign, sub_eq_add_neg]
  exact (coordinate corner.1).prod (coordinate corner.2)

noncomputable def tileCornerSector (a b c s : ℝ) (corner : Bool × Bool) : Set (ℝ × ℝ) :=
  (cornerCoordinates corner ∘ planeFrame a b c s) ⁻¹' positiveQuarterDisk

theorem tile_corner_sector_area
    (a b c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1) (corner : Bool × Bool) :
    ENNReal.ofReal (Real.pi / 16) ≤ volume (tileCornerSector a b c s corner) := by
  unfold tileCornerSector
  rw [((corner_coordinates_preserve_volume corner).comp
    (plane_frame_preserves_volume a b c s unit)).measure_preimage measurable_quarter_disk.nullMeasurableSet]
  exact quarter_disk_area_lower

theorem measurable_tile_corner_sector
    (a b c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1) (corner : Bool × Bool) :
    MeasurableSet (tileCornerSector a b c s corner) :=
  measurable_quarter_disk.preimage (((corner_coordinates_preserve_volume corner).comp
    (plane_frame_preserves_volume a b c s unit)).measurable)

private theorem quarter_coordinates_close
    (p : ℝ × ℝ) (inQuarter : p ∈ positiveQuarterDisk) : p.1 < 1 / 2 ∧ p.2 < 1 / 2 := by
  obtain ⟨xPos, yPos, near⟩ := inQuarter
  have coord (x y : ℝ) (xp : 0 < x) (yp : 0 < y) (disk : x ^ 2 + y ^ 2 ≤ 1 / 4) :
      x < 1 / 2 := by
    by_contra! bad
    have lower := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) bad 2
    nlinarith [sq_pos_of_pos yp]
  exact ⟨coord p.1 p.2 xPos yPos near, coord p.2 p.1 yPos xPos (by linarith)⟩

private theorem corner_sector_positive_orthant
    (a b c s : ℝ) (corner : Bool × Bool) (p : ℝ × ℝ)
    (member : p ∈ tileCornerSector a b c s corner) :
    0 < cornerSign corner.1 * (planeFrame a b c s p).1 ∧
      0 < cornerSign corner.2 * (planeFrame a b c s p).2 := by
  have q := quarter_coordinates_close _ member
  change 1 / 2 - cornerSign corner.1 * (planeFrame a b c s p).1 < 1 / 2 ∧
    1 / 2 - cornerSign corner.2 * (planeFrame a b c s p).2 < 1 / 2 at q
  exact ⟨by linarith [q.1], by linarith [q.2]⟩

theorem two_corner_sectors_disjoint
    (a b c s : ℝ) (first second : Bool × Bool) (different : first ≠ second) :
    Disjoint (tileCornerSector a b c s first) (tileCornerSector a b c s second) := by
  rw [Set.disjoint_left]
  intro p hFirst hSecond
  obtain ⟨firstX, firstY⟩ := corner_sector_positive_orthant a b c s first p hFirst
  obtain ⟨secondX, secondY⟩ := corner_sector_positive_orthant a b c s second p hSecond
  have sameAxis {x : ℝ} {u v : Bool} (a : 0 < cornerSign u * x) (b : 0 < cornerSign v * x) :
      u = v := by
    cases u <;> cases v <;> simp [cornerSign] at a b ⊢ <;> linarith
  exact different (Prod.ext (sameAxis firstX secondX) (sameAxis firstY secondY))

theorem tile_corner_sector_in_tile
    (a b c s : ℝ) (corner : Bool × Bool) :
    tileCornerSector a b c s corner ⊆ coveringSquare a b c s := by
  intro p member
  obtain ⟨loX, loY, _⟩ := show cornerCoordinates corner (planeFrame a b c s p) ∈
      positiveQuarterDisk from member
  obtain ⟨hiX, hiY⟩ := corner_sector_positive_orthant a b c s corner p member
  change 0 < 1 / 2 - cornerSign corner.1 * (planeFrame a b c s p).1 at loX
  change 0 < 1 / 2 - cornerSign corner.2 * (planeFrame a b c s p).2 at loY
  change |(planeFrame a b c s p).1| ≤ 1 / 2 ∧ |(planeFrame a b c s p).2| ≤ 1 / 2
  have bound (side : Bool) (v : ℝ) (lo : 0 < cornerSign side * v)
      (hi : 0 < 1 / 2 - cornerSign side * v) : |v| ≤ 1 / 2 := by
    apply abs_le.mpr
    cases side <;> norm_num [cornerSign] at lo hi <;> constructor <;> linarith
  exact ⟨bound _ _ hiX loX, bound _ _ hiY loY⟩

theorem tile_corner_sector_close
    (a b c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1) (corner : Bool × Bool) (p : ℝ × ℝ)
    (member : p ∈ tileCornerSector a b c s corner) :
    (p.1 - (tileCorner a b c s corner).1) ^ 2 +
      (p.2 - (tileCorner a b c s corner).2) ^ 2 ≤ 1 / 4 := by
  have cornerImage :
      planeFrame a b c s (tileCorner a b c s corner) =
        (cornerSign corner.1 / 2, cornerSign corner.2 / 2) := by
    unfold planeFrame tileCorner
    dsimp only
    ext
    · linear_combination (cornerSign corner.1 / 2) * unit
    · linear_combination (cornerSign corner.2 / 2) * unit
  have distance := plane_frame_squared_distance a b c s unit p (tileCorner a b c s corner)
  rw [cornerImage] at distance
  have near := (show cornerCoordinates corner (planeFrame a b c s p) ∈
      positiveQuarterDisk from member).2.2
  change (1 / 2 - cornerSign corner.1 * (planeFrame a b c s p).1) ^ 2 +
      (1 / 2 - cornerSign corner.2 * (planeFrame a b c s p).2) ^ 2 ≤ 1 / 4 at near
  have coordinate (side : Bool) (u : ℝ) :
      (1 / 2 - cornerSign side * u) ^ 2 = (u - cornerSign side / 2) ^ 2 := by
    cases side <;> norm_num [cornerSign] <;> ring
  rw [coordinate, coordinate] at near
  exact distance ▸ near


theorem tile_corner_eq_frame_point (a b c s : ℝ) (vertex : Bool × Bool) :
    tileCorner a b c s vertex = planeFramePoint a b c s
      (if vertex.1 then 1 / 2 else -(1 / 2)) (if vertex.2 then 1 / 2 else -(1 / 2)) := by
  rcases vertex with ⟨x,y⟩
  cases x <;> cases y <;> simp [tileCorner, planeFramePoint, cornerSign, neg_div]
