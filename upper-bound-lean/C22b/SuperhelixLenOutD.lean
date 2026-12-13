module

public import C22b.SuperhelixLenBase

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_24 : List Int := [542279758645965, 542414699851094, 542532890809342, 542634823057713, 542721116329643, 542792484373972, 542849713507053, 542893655469125, 542925234179268, 542945463813337, 542955473598839, 542956533180066, 542950071645434, 542937683498801, 542921115996957, 542902234206653]
private lemma lenOut_c_24 : allPos s0Out_24 = true ∧ sumCellLen true 512 384 s0Out_24 ≤ 106583063012248 := by decide
private lemma lenOut_i_24 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((400 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106583063012248 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_24 384 400 106583063012248 rfl lenOut_c_24
private def s0Out_25 : List Int := [542882962567323, 542865204327930, 542850742626172, 542841128945202, 542837566087657, 542840793637747, 542850984223003, 542867658843407, 542889629182622, 542914974160780, 542941056945376, 542964587067366, 542981730049485, 542988263983457, 542979778849125, 542951910311867]
private lemma lenOut_c_25 : allPos s0Out_25 = true ∧ sumCellLen true 512 400 s0Out_25 ≤ 106606583312549 := by decide
private lemma lenOut_i_25 : ∫ u in ((2 * (400 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106606583312549 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_25 400 416 106606583312549 rfl lenOut_c_25
private def s0Out_26 : List Int := [542900595661832, 542822336006220, 542714446345186, 542575274230170, 542404368627797, 542202583453004, 541972104793779, 541716396680359, 541440066741437, 541148659538733, 540848391109439, 540545842710414, 540247634577735, 539960101516557, 539688991370688, 539439205093730]
private lemma lenOut_c_26 : allPos s0Out_26 = true ∧ sumCellLen true 512 416 s0Out_26 ≤ 106315104718199 := by decide
private lemma lenOut_i_26 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((432 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106315104718199 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_26 416 432 106315104718199 rfl lenOut_c_26
private def s0Out_27 : List Int := [539214593590220, 539017822103399, 538850308084347, 538712233544779, 538602628173096, 538519515221205, 538460108543093, 538421046338415, 538398645246479, 538389157544392, 538389014382235, 538395039248209, 538404618141058, 538415816118021, 538427433780928, 538439001610220]
private lemma lenOut_c_27 : allPos s0Out_27 = true ∧ sumCellLen true 512 432 s0Out_27 ≤ 105756737199778 := by decide
private lemma lenOut_i_27 : ∫ u in ((2 * (432 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105756737199778 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_27 432 448 105756737199778 rfl lenOut_c_27
private def s0Out_28 : List Int := [538450714550397, 538463313566235, 538477924714936, 538495869326681, 538518460935589, 538546805497533, 538581621110187, 538623091934975, 538670768419445, 538723522420938, 538779561686844, 538836503652671, 538891503996215, 538941431167143, 538983074493768, 539013370732707]
private lemma lenOut_c_28 : allPos s0Out_28 = true ∧ sumCellLen true 512 448 s0Out_28 ≤ 105780065003653 := by decide
private lemma lenOut_i_28 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((464 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105780065003653 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_28 448 464 105780065003653 rfl lenOut_c_28
private def s0Out_29 : List Int := [539029632265024, 539029759697418, 539012422435068, 538977192814611, 538924622483870, 538856253678009, 538774562589543, 538682836834966, 538584993737788, 538485350431176, 538388360313097, 538298332910346, 538219155530371, 538154035114406, 538105277448675, 538074118445006]
private lemma lenOut_c_29 : allPos s0Out_29 = true ∧ sumCellLen true 512 464 s0Out_29 ≤ 105762086039552 := by decide
private lemma lenOut_i_29 : ∫ u in ((2 * (464 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105762086039552 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_29 464 480 105762086039552 rfl lenOut_c_29
private def s0Out_30 : List Int := [538060618754691, 538063628786913, 538080826570883, 538108826163077, 538143349783757, 538179452876481, 538211788081578, 538234891899772, 538243476721575, 538232710967275, 538198471288351, 538137553017906, 538047828153044, 537928343861844, 537779358559941, 537602316691484]
private lemma lenOut_c_30 : allPos s0Out_30 = true ∧ sumCellLen true 512 480 s0Out_30 ≤ 105658944608695 := by decide
private lemma lenOut_i_30 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((496 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105658944608695 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_30 480 496 105658944608695 rfl lenOut_c_30
private def s0Out_31 : List Int := [537399767170402, 537175233720627, 536933047856271, 536678156814014, 536415919297434, 536151901434738, 535891683977725, 535640689652937, 535404036951381, 535186423767474, 534992041454231, 534824517298791, 534686881358192, 534581552188526, 534510335337408, 534474428565365]
private lemma lenOut_c_31 : allPos s0Out_31 = true ∧ sumCellLen true 512 496 s0Out_31 ≤ 105188232433971 := by decide
private lemma lenOut_i_31 : ∫ u in ((2 * (496 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105188232433971 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_31 496 512 105188232433971 rfl lenOut_c_31
private lemma p_0_0 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (213189646324797 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_24 lenOut_i_25
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (212071841917977 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_26 lenOut_i_27
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211542151043205 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_28 lenOut_i_29
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210847177042666 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_30 lenOut_i_31
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (425261488242774 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422389328085871 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partD : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (847650816328645 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
