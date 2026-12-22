module

public import C22b.SuperhelixLenOutA
public import C22b.SuperhelixLenOutB
public import C22b.SuperhelixLenOutC
public import C22b.SuperhelixLenOutD
import C22b.SuperhelixDistOI2a1

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private lemma strandLen_out_ab : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (1629743909883266 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) strandLen_out_partA strandLen_out_partB
  convert h using 1; ring

private lemma strandLen_out_cd : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (1629743909883266 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) strandLen_out_partC strandLen_out_partD
  convert h using 1; ring

lemma strandLen_out_le : ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel true 1 u‖ ≤ (3259487819766532 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) strandLen_out_ab strandLen_out_cd
  have h0 : (2 * (0 : ℝ)) * Real.pi / (512 : ℝ) = 0 := by norm_num
  have h1 : (2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ) = 2 * Real.pi := by push_cast; ring
  rw [h0, h1] at h
  convert h using 1; ring

end TightKnotC22b
