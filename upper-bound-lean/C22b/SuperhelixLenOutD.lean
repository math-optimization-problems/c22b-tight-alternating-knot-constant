module

public import C22b.SuperhelixLenBase
import C22b.VZMono

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_24 : List Int := [542279758645965, 542414699851094, 542532890809341, 542634823057713, 542721116329643, 542792484373972, 542849713507051, 542893655469126, 542925234179271, 542945463813341, 542955473598840, 542956533180066, 542950071645435, 542937683498800, 542921115996956, 542902234206652]
private lemma lenOut_c_24 : allPos s0Out_24 = true ∧ sumCellLen512 true 384 s0Out_24 ≤ 106583412757639 := by decide +kernel
private lemma lenOut_i_24 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((400 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106583412757639 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_24 384 400 106583412757639 rfl (by decide) lenOut_c_24
private def s0Out_25 : List Int := [542882962567322, 542865204327930, 542850742626174, 542841128945195, 542837566087654, 542840793637748, 542850984223002, 542867658843406, 542889629182621, 542914974160780, 542941056945377, 542964587067367, 542981730049486, 542988263983458, 542979778849125, 542951910311864]
private lemma lenOut_c_25 : allPos s0Out_25 = true ∧ sumCellLen512 true 400 s0Out_25 ≤ 106606281401364 := by decide +kernel
private lemma lenOut_i_25 : ∫ u in ((2 * (400 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106606281401364 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_25 400 416 106606281401364 rfl (by decide) lenOut_c_25
private def s0Out_26 : List Int := [542900595661831, 542822336006219, 542714446345186, 542575274230167, 542404368627797, 542202583453004, 541972104793781, 541716396680358, 541440066741437, 541148659538732, 540848391109441, 540545842710411, 540247634577728, 539960101516556, 539688991370690, 539439205093731]
private lemma lenOut_c_26 : allPos s0Out_26 = true ∧ sumCellLen512 true 416 s0Out_26 ≤ 106314402624797 := by decide +kernel
private lemma lenOut_i_26 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((432 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106314402624797 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_26 416 432 106314402624797 rfl (by decide) lenOut_c_26
private def s0Out_27 : List Int := [539214593590215, 539017822103398, 538850308084356, 538712233544778, 538602628173097, 538519515221203, 538460108543094, 538421046338419, 538398645246481, 538389157544386, 538389014382238, 538395039248209, 538404618141056, 538415816118023, 538427433780929, 538439001610222]
private lemma lenOut_c_27 : allPos s0Out_27 = true ∧ sumCellLen512 true 432 s0Out_27 ≤ 105755446166779 := by decide +kernel
private lemma lenOut_i_27 : ∫ u in ((2 * (432 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105755446166779 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_27 432 448 105755446166779 rfl (by decide) lenOut_c_27
private def s0Out_28 : List Int := [538450714550399, 538463313566234, 538477924714934, 538495869326680, 538518460935589, 538546805497531, 538581621110186, 538623091934977, 538670768419443, 538723522420937, 538779561686845, 538836503652669, 538891503996215, 538941431167148, 538983074493759, 539013370732706]
private lemma lenOut_c_28 : allPos s0Out_28 = true ∧ sumCellLen512 true 448 s0Out_28 ≤ 105779159764747 := by decide +kernel
private lemma lenOut_i_28 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((464 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105779159764747 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_28 448 464 105779159764747 rfl (by decide) lenOut_c_28
private def s0Out_29 : List Int := [539029632265026, 539029759697418, 539012422435071, 538977192814613, 538924622483867, 538856253678010, 538774562589542, 538682836834966, 538584993737790, 538485350431176, 538388360313096, 538298332910345, 538219155530380, 538154035114405, 538105277448675, 538074118445006]
private lemma lenOut_c_29 : allPos s0Out_29 = true ∧ sumCellLen512 true 464 s0Out_29 ≤ 105761669781999 := by decide +kernel
private lemma lenOut_i_29 : ∫ u in ((2 * (464 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105761669781999 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_29 464 480 105761669781999 rfl (by decide) lenOut_c_29
private def s0Out_30 : List Int := [538060618754693, 538063628786914, 538080826570881, 538108826163078, 538143349783758, 538179452876481, 538211788081577, 538234891899773, 538243476721573, 538232710967276, 538198471288356, 538137553017906, 538047828153047, 537928343861843, 537779358559939, 537602316691480]
private lemma lenOut_c_30 : allPos s0Out_30 = true ∧ sumCellLen512 true 480 s0Out_30 ≤ 105658780493564 := by decide +kernel
private lemma lenOut_i_30 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((496 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105658780493564 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_30 480 496 105658780493564 rfl (by decide) lenOut_c_30
private def s0Out_31 : List Int := [537399767170404, 537175233720627, 536933047856271, 536678156814012, 536415919297435, 536151901434737, 535891683977725, 535640689652937, 535404036951378, 535186423767477, 534992041454230, 534824517298794, 534686881358192, 534581552188526, 534510335337411, 534474428565365]
private lemma lenOut_c_31 : allPos s0Out_31 = true ∧ sumCellLen512 true 496 s0Out_31 ≤ 105188172867309 := by decide +kernel
private lemma lenOut_i_31 : ∫ u in ((2 * (496 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105188172867309 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_31 496 512 105188172867309 rfl (by decide) lenOut_c_31
private lemma p_0_0 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (213189694159003 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_24 lenOut_i_25
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (212069848791576 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_26 lenOut_i_27
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211540829546746 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_28 lenOut_i_29
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210846953360873 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_30 lenOut_i_31
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (425259542950579 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422387782907619 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partD : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (847647325858198 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
