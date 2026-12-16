module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixLenOutD

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_0 : List Int := [534474428565365, 534510335337411, 534581552188526, 534686881358192, 534824517298794, 534992041454230, 535186423767477, 535404036951378, 535640689652937, 535891683977725, 536151901434737, 536415919297435, 536678156814012, 536933047856271, 537175233720627, 537399767170404]
private lemma lenOut_c_0 : allPos s0Out_0 = true ∧ sumCellLen512 true 0 s0Out_0 ≤ 105188172867309 := by decide +kernel
private lemma lenOut_i_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((16 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105188172867309 : ℝ) / scaleR := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat] using
    int_norm_strandVel_chunk_le_of_bound_512 true s0Out_0 0 16 105188172867309 rfl (by decide) lenOut_c_0
private def s0Out_1 : List Int := [537602316691480, 537779358559939, 537928343861843, 538047828153047, 538137553017906, 538198471288356, 538232710967276, 538243476721573, 538234891899773, 538211788081577, 538179452876481, 538143349783758, 538108826163078, 538080826570881, 538063628786914, 538060618754693]
private lemma lenOut_c_1 : allPos s0Out_1 = true ∧ sumCellLen512 true 16 s0Out_1 ≤ 105658780493564 := by decide +kernel
private lemma lenOut_i_1 : ∫ u in ((2 * (16 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105658780493564 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_1 16 32 105658780493564 rfl (by decide) lenOut_c_1
private def s0Out_2 : List Int := [538074118445006, 538105277448675, 538154035114405, 538219155530380, 538298332910345, 538388360313096, 538485350431176, 538584993737790, 538682836834966, 538774562589542, 538856253678010, 538924622483867, 538977192814613, 539012422435071, 539029759697418, 539029632265026]
private lemma lenOut_c_2 : allPos s0Out_2 = true ∧ sumCellLen512 true 32 s0Out_2 ≤ 105761669781999 := by decide +kernel
private lemma lenOut_i_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((48 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105761669781999 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_2 32 48 105761669781999 rfl (by decide) lenOut_c_2
private def s0Out_3 : List Int := [539013370732706, 538983074493759, 538941431167148, 538891503996215, 538836503652669, 538779561686845, 538723522420937, 538670768419443, 538623091934977, 538581621110186, 538546805497531, 538518460935589, 538495869326680, 538477924714934, 538463313566234, 538450714550399]
private lemma lenOut_c_3 : allPos s0Out_3 = true ∧ sumCellLen512 true 48 s0Out_3 ≤ 105779159764747 := by decide +kernel
private lemma lenOut_i_3 : ∫ u in ((2 * (48 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105779159764747 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_3 48 64 105779159764747 rfl (by decide) lenOut_c_3
private def s0Out_4 : List Int := [538439001610222, 538427433780929, 538415816118023, 538404618141056, 538395039248209, 538389014382238, 538389157544386, 538398645246481, 538421046338419, 538460108543094, 538519515221203, 538602628173097, 538712233544778, 538850308084356, 539017822103398, 539214593590215]
private lemma lenOut_c_4 : allPos s0Out_4 = true ∧ sumCellLen512 true 64 s0Out_4 ≤ 105755446166779 := by decide +kernel
private lemma lenOut_i_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((80 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105755446166779 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_4 64 80 105755446166779 rfl (by decide) lenOut_c_4
private def s0Out_5 : List Int := [539439205093731, 539688991370690, 539960101516556, 540247634577728, 540545842710411, 540848391109441, 541148659538732, 541440066741437, 541716396680358, 541972104793781, 542202583453004, 542404368627797, 542575274230167, 542714446345186, 542822336006219, 542900595661831]
private lemma lenOut_c_5 : allPos s0Out_5 = true ∧ sumCellLen512 true 80 s0Out_5 ≤ 106314402624797 := by decide +kernel
private lemma lenOut_i_5 : ∫ u in ((2 * (80 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106314402624797 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_5 80 96 106314402624797 rfl (by decide) lenOut_c_5
private def s0Out_6 : List Int := [542951910311864, 542979778849125, 542988263983458, 542981730049486, 542964587067367, 542941056945377, 542914974160780, 542889629182621, 542867658843406, 542850984223002, 542840793637748, 542837566087654, 542841128945195, 542850742626174, 542865204327930, 542882962567322]
private lemma lenOut_c_6 : allPos s0Out_6 = true ∧ sumCellLen512 true 96 s0Out_6 ≤ 106606281401364 := by decide +kernel
private lemma lenOut_i_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((112 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106606281401364 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_6 96 112 106606281401364 rfl (by decide) lenOut_c_6
private def s0Out_7 : List Int := [542902234206652, 542921115996956, 542937683498800, 542950071645435, 542956533180066, 542955473598840, 542945463813341, 542925234179271, 542893655469126, 542849713507051, 542792484373972, 542721116329643, 542634823057713, 542532890809341, 542414699851094, 542279758645965]
private lemma lenOut_c_7 : allPos s0Out_7 = true ∧ sumCellLen512 true 112 s0Out_7 ≤ 106583412757639 := by decide +kernel
private lemma lenOut_i_7 : ∫ u in ((2 * (112 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106583412757639 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_7 112 128 106583412757639 rfl (by decide) lenOut_c_7
private lemma p_0_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210846953360873 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_0 lenOut_i_1
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211540829546746 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_2 lenOut_i_3
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (212069848791576 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_4 lenOut_i_5
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (213189694159003 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_6 lenOut_i_7
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422387782907619 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (425259542950579 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partA : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (847647325858198 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
