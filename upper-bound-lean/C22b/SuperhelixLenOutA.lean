module

public import C22b.SuperhelixLenBase

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_0 : List Int := [534474428565365, 534510335337408, 534581552188526, 534686881358192, 534824517298791, 534992041454231, 535186423767474, 535404036951380, 535640689652938, 535891683977725, 536151901434737, 536415919297435, 536678156814012, 536933047856271, 537175233720627, 537399767170402]
private lemma lenOut_c_0 : allPos s0Out_0 = true ∧ sumCellLen true 512 0 s0Out_0 ≤ 105188232433971 := by decide
private lemma lenOut_i_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((16 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105188232433971 : ℝ) / scaleR := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat] using
    int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_0 0 16 105188232433971 rfl lenOut_c_0
private def s0Out_1 : List Int := [537602316691482, 537779358559939, 537928343861843, 538047828153044, 538137553017906, 538198471288355, 538232710967276, 538243476721575, 538234891899773, 538211788081577, 538179452876482, 538143349783758, 538108826163077, 538080826570880, 538063628786914, 538060618754692]
private lemma lenOut_c_1 : allPos s0Out_1 = true ∧ sumCellLen true 512 16 s0Out_1 ≤ 105658944608692 := by decide
private lemma lenOut_i_1 : ∫ u in ((2 * (16 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105658944608692 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_1 16 32 105658944608692 rfl lenOut_c_1
private def s0Out_2 : List Int := [538074118445006, 538105277448675, 538154035114406, 538219155530376, 538298332910345, 538388360313097, 538485350431178, 538584993737789, 538682836834966, 538774562589542, 538856253678009, 538924622483866, 538977192814610, 539012422435071, 539029759697418, 539029632265026]
private lemma lenOut_c_2 : allPos s0Out_2 = true ∧ sumCellLen true 512 32 s0Out_2 ≤ 105762086039552 := by decide
private lemma lenOut_i_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((48 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105762086039552 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_2 32 48 105762086039552 rfl lenOut_c_2
private def s0Out_3 : List Int := [539013370732706, 538983074493759, 538941431167143, 538891503996216, 538836503652670, 538779561686847, 538723522420937, 538670768419445, 538623091934977, 538581621110185, 538546805497532, 538518460935589, 538495869326679, 538477924714934, 538463313566234, 538450714550400]
private lemma lenOut_c_3 : allPos s0Out_3 = true ∧ sumCellLen true 512 48 s0Out_3 ≤ 105780065003651 := by decide
private lemma lenOut_i_3 : ∫ u in ((2 * (48 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105780065003651 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_3 48 64 105780065003651 rfl lenOut_c_3
private def s0Out_4 : List Int := [538439001610220, 538427433780929, 538415816118021, 538404618141058, 538395039248211, 538389014382235, 538389157544388, 538398645246481, 538421046338418, 538460108543091, 538519515221204, 538602628173096, 538712233544778, 538850308084351, 539017822103398, 539214593590215]
private lemma lenOut_c_4 : allPos s0Out_4 = true ∧ sumCellLen true 512 64 s0Out_4 ≤ 105756737199773 := by decide
private lemma lenOut_i_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((80 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105756737199773 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_4 64 80 105756737199773 rfl lenOut_c_4
private def s0Out_5 : List Int := [539439205093729, 539688991370689, 539960101516555, 540247634577733, 540545842710413, 540848391109439, 541148659538732, 541440066741436, 541716396680359, 541972104793781, 542202583453003, 542404368627797, 542575274230169, 542714446345188, 542822336006221, 542900595661832]
private lemma lenOut_c_5 : allPos s0Out_5 = true ∧ sumCellLen true 512 80 s0Out_5 ≤ 106315104718199 := by decide
private lemma lenOut_i_5 : ∫ u in ((2 * (80 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106315104718199 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_5 80 96 106315104718199 rfl lenOut_c_5
private def s0Out_6 : List Int := [542951910311868, 542979778849127, 542988263983458, 542981730049485, 542964587067366, 542941056945377, 542914974160780, 542889629182622, 542867658843406, 542850984223004, 542840793637748, 542837566087657, 542841128945201, 542850742626173, 542865204327930, 542882962567322]
private lemma lenOut_c_6 : allPos s0Out_6 = true ∧ sumCellLen true 512 96 s0Out_6 ≤ 106606583312548 := by decide
private lemma lenOut_i_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((112 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106606583312548 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_6 96 112 106606583312548 rfl lenOut_c_6
private def s0Out_7 : List Int := [542902234206653, 542921115996958, 542937683498800, 542950071645435, 542956533180066, 542955473598839, 542945463813335, 542925234179271, 542893655469125, 542849713507053, 542792484373972, 542721116329643, 542634823057713, 542532890809341, 542414699851094, 542279758645965]
private lemma lenOut_c_7 : allPos s0Out_7 = true ∧ sumCellLen true 512 112 s0Out_7 ≤ 106583063012248 := by decide
private lemma lenOut_i_7 : ∫ u in ((2 * (112 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106583063012248 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_7 112 128 106583063012248 rfl lenOut_c_7
private lemma p_0_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210847177042663 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_0 lenOut_i_1
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211542151043203 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_2 lenOut_i_3
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (212071841917972 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_4 lenOut_i_5
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (213189646324796 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_6 lenOut_i_7
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422389328085866 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (425261488242768 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partA : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (847650816328634 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
