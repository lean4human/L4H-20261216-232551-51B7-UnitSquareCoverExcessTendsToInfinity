import Target
import Mathlib

namespace SquareCover

private theorem span_le_one {x y u v : ℝ}
    (leftLow : |x - u| ≤ 1/2) (leftHigh : |x + u| ≤ 1/2)
    (rightLow : |y - v| ≤ 1/2) (rightHigh : |y + v| ≤ 1/2) :
    |y - x| + |u| + |v| ≤ 1 := by
  obtain ⟨ll, lu⟩ := abs_le.mp leftLow
  obtain ⟨hl, hu⟩ := abs_le.mp leftHigh
  obtain ⟨rl, ru⟩ := abs_le.mp rightLow
  obtain ⟨sl, su⟩ := abs_le.mp rightHigh
  simp only [abs_eq_max_neg, max_add, add_max, max_le_iff]
  repeat' (first | apply And.intro | linarith)

/-- The two portions of a rotated unit square on parallel vertical
lines of spacing greater than one have total length strictly below one. -/
theorem two_vertical_sections {a b c s x y0 z y1 h k : ℝ}
    (unit : c ^ 2 + s ^ 2 = 1) (separation : 1 < z - x)
    (hh : 0 ≤ h) (hk : 0 ≤ k)
    (leftLow : insideUnit37327 a b c s x (y0 - h))
    (leftHigh : insideUnit37327 a b c s x (y0 + h))
    (rightLow : insideUnit37327 a b c s z (y1 - k))
    (rightHigh : insideUnit37327 a b c s z (y1 + k)) :
    2 * (h+k) < 1 := by
  let w := z-x
  let v := y1-y0
  have first : |c*w+s*v| + |s| * (h+k) ≤ 1 := by
    let left := c*(x-a)+s*(y0-b)
    let right := c*(z-a)+s*(y1-b)
    have hLow : |left - s*h| ≤ 1/2 := by
      convert leftLow.1 using 2
      dsimp [left]; ring
    have hHigh : |left + s*h| ≤ 1/2 := by
      convert leftHigh.1 using 2
      dsimp [left]; ring
    have kLow : |right - s*k| ≤ 1/2 := by
      convert rightLow.1 using 2
      dsimp [right]; ring
    have kHigh : |right + s*k| ≤ 1/2 := by
      convert rightHigh.1 using 2
      dsimp [right]; ring
    have bound := span_le_one hLow hHigh kLow kHigh
    have diff : right-left = c*w+s*v := by dsimp [left,right,w,v]; ring
    rw [diff, abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hk] at bound
    linarith [mul_add |s| h k]
  have second : |c*v-s*w| + |c| * (h+k) ≤ 1 := by
    let left := c*(y0-b)-s*(x-a)
    let right := c*(y1-b)-s*(z-a)
    have hLow : |left - c*h| ≤ 1/2 := by
      convert leftLow.2 using 2
      dsimp [left]; ring
    have hHigh : |left + c*h| ≤ 1/2 := by
      convert leftHigh.2 using 2
      dsimp [left]; ring
    have kLow : |right - c*k| ≤ 1/2 := by
      convert rightLow.2 using 2
      dsimp [right]; ring
    have kHigh : |right + c*k| ≤ 1/2 := by
      convert rightHigh.2 using 2
      dsimp [right]; ring
    have bound := span_le_one hLow hHigh kLow kHigh
    have diff : right-left = c*v-s*w := by dsimp [left,right,w,v]; ring
    rw [diff, abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hk] at bound
    linarith [mul_add |c| h k]
  have wPositive : 0 < w := by dsimp [w]; linarith
  have weighted : w ≤ |c| * |c*w+s*v| + |s| * |c*v-s*w| := by
    have cancel : c*(c*w+s*v)-s*(c*v-s*w) = w := by
      linear_combination w * unit
    simpa only [cancel, abs_of_pos wPositive, abs_mul] using abs_sub (c*(c*w+s*v)) (s*(c*v-s*w))
  have span : w + (|c| * |s|)*(2*(h+k)) ≤ |c| + |s| := by
    have f := mul_le_mul_of_nonneg_left first (abs_nonneg c)
    have g := mul_le_mul_of_nonneg_left second (abs_nonneg s)
    nlinarith
  have cBound : |c| ≤ 1 := by
    by_contra! large
    have product := mul_pos (sub_pos.mpr large) (show 0 < |c| + 1 by positivity)
    nlinarith [sq_abs c, sq_nonneg s]
  have sBound : |s| ≤ 1 := by
    by_contra! large
    have product := mul_pos (sub_pos.mpr large) (show 0 < |s| + 1 by positivity)
    nlinarith [sq_abs s, sq_nonneg c]
  by_contra! total
  have axes := mul_nonneg (sub_nonneg.mpr cBound) (sub_nonneg.mpr sBound)
  have product := mul_le_mul_of_nonneg_left total (mul_nonneg (abs_nonneg c) (abs_nonneg s))
  change 1 < w at separation
  nlinarith

private theorem swap_coordinates {a b c s x y : ℝ}
    (fits : insideUnit37327 a b c s x y) : insideUnit37327 b a s c y x := by
  refine ⟨?_, ?_⟩
  · simpa only [add_comm] using fits.1
  · have opposite : s * (x - a) - c * (y - b) = -(c * (y - b) - s * (x - a)) := by ring
    change |s * (x - a) - c * (y - b)| ≤ 1/2
    simpa only [opposite, abs_neg] using fits.2

theorem two_horizontal_sections {a b c s x0 y x1 z h k : ℝ}
    (unit : c ^ 2 + s ^ 2 = 1) (separation : 1 < z - y)
    (hh : 0 ≤ h) (hk : 0 ≤ k)
    (lowerLeft : insideUnit37327 a b c s (x0 - h) y)
    (lowerRight : insideUnit37327 a b c s (x0 + h) y)
    (upperLeft : insideUnit37327 a b c s (x1 - k) z)
    (upperRight : insideUnit37327 a b c s (x1 + k) z) :
    2 * (h+k) < 1 :=
  two_vertical_sections (by simpa only [add_comm] using unit) separation hh hk
    (swap_coordinates lowerLeft) (swap_coordinates lowerRight)
    (swap_coordinates upperLeft) (swap_coordinates upperRight)

theorem one_vertical_section {a b c s x y h : ℝ} (hh : 0 ≤ h)
    (lower : insideUnit37327 a b c s x (y - h))
    (upper : insideUnit37327 a b c s x (y + h)) :
    max |c| |s| * (2 * h) ≤ 1 := by
  let u := c * (x-a) + s * (y-b)
  let v := c * (y-b) - s * (x-a)
  have lowerU : |u - s*h| ≤ 1/2 := by
    convert lower.1 using 2
    dsimp [u]; ring
  have upperU : |u + s*h| ≤ 1/2 := by
    convert upper.1 using 2
    dsimp [u]; ring
  have lowerV : |v - c*h| ≤ 1/2 := by
    convert lower.2 using 2
    dsimp [v]; ring
  have upperV : |v + c*h| ≤ 1/2 := by
    convert upper.2 using 2
    dsimp [v]; ring
  have uBound := span_le_one lowerU upperU lowerU upperU
  have vBound := span_le_one lowerV upperV lowerV upperV
  simp only [sub_self, abs_zero, zero_add, abs_mul, abs_of_nonneg hh] at uBound vBound
  rcases le_total |c| |s| with le | ge
  · rw [max_eq_right le]
    linarith
  · rw [max_eq_left ge]
    linarith

theorem explicit_excess_from_section_energy
    {n k loss energy : ℝ} (kPositive : 1 ≤ k) (lossNonneg : 0 ≤ loss)
    (lossLe : loss ≤ k) (fromSections : n < k + energy)
    (energyLe : energy ≤ 4 * (81 * 6100 * loss)^2 + loss) :
    n < 10^12 * k^2 := by
  have lossSquare : loss^2 ≤ k^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lossLe) (show 0 ≤ k + loss by linarith)]
  have kSquare : k ≤ k^2 := by
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr kPositive)]
  norm_num at energyLe ⊢
  nlinarith

example : (2 : ℝ) * (1/50 + 1/50) < 1 := by
  apply two_vertical_sections (a := 0) (b := 0) (c := 3/5) (s := 4/5)
    (x := -3/5) (y0 := 0) (z := 3/5) (y1 := 0)
  all_goals norm_num [insideUnit37327]

end SquareCover

#print axioms SquareCover.two_vertical_sections
#print axioms SquareCover.two_horizontal_sections
#print axioms SquareCover.one_vertical_section
#print axioms SquareCover.explicit_excess_from_section_energy
