module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixDistOI2B1

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_16 : List Int := [538636556473053, 538632761434260, 538625208391022, 538613971229904, 538599160445872, 538580923034229, 538559442719302, 538534940639744, 538507676451401, 538477949603698, 538446100331855, 538412509727307, 538377598135111, 538341821099321, 538305662145518, 538269621847644]
private lemma lenOut_c_16 : allPos s0Out_16 = true ∧ sumCellLen512 true 256 s0Out_16 ≤ 105741969331371 := by decide +kernel
private lemma lenOut_i_16 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((272 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105741969331371 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_16 256 272 105741969331371 rfl (by decide) lenOut_c_16
private def s0Out_17 : List Int := [538234202860266, 538199890907412, 538167132076145, 538136307171451, 538107704315264, 538081491400837, 538057690391786, 538036155741780, 538016559340649, 537998384318946, 537980929731134, 537963327572732, 537944572803186, 537923566085481, 537899167907309, 537870261697739]
private lemma lenOut_c_17 : allPos s0Out_17 = true ∧ sumCellLen512 true 272 s0Out_17 ≤ 105652868687102 := by decide +kernel
private lemma lenOut_i_17 : ∫ u in ((2 * (272 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105652868687102 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_17 272 288 105652868687102 rfl (by decide) lenOut_c_17
private def s0Out_18 : List Int := [537835822601844, 537794987800988, 537747123743192, 537691885423579, 537629262965488, 537559611213035, 537483658856852, 537402494754515, 537317530531646, 537230440180145, 537143079100080, 537057386717672, 536975278300841, 536898532725308, 536828683589909, 536766921148581]
private lemma lenOut_c_18 : allPos s0Out_18 = true ∧ sumCellLen512 true 288 s0Out_18 ≤ 105515038271768 := by decide +kernel
private lemma lenOut_i_18 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((304 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105515038271768 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_18 288 304 105515038271768 rfl (by decide) lenOut_c_18
private def s0Out_19 : List Int := [536714011997936, 536670242373135, 536635389368106, 536608722547843, 536589036431051, 536574712339137, 536563806271071, 536554157861232, 536543514187157, 536529661249777, 536510555398116, 536484446841339, 536449987724398, 536406318063486, 536353124139643, 536290665688777]
private lemma lenOut_c_19 : allPos s0Out_19 = true ∧ sumCellLen512 true 304 s0Out_19 ≤ 105356944305393 := by decide +kernel
private lemma lenOut_i_19 : ∫ u in ((2 * (304 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105356944305393 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_19 304 320 105356944305393 rfl (by decide) lenOut_c_19
private def s0Out_20 : List Int := [536219770297994, 536141795660502, 536058562549628, 535972263327806, 535885352316081, 535800425264992, 535720095442233, 535646873502369, 535583057453295, 535530637829226, 535491221805095, 535465978595030, 535455607173387, 535460326206975, 535479885094997, 535513594170176]
private lemma lenOut_c_20 : allPos s0Out_20 = true ∧ sumCellLen512 true 320 s0Out_20 ≤ 105196520264633 := by decide +kernel
private lemma lenOut_i_20 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((336 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105196520264633 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_20 320 336 105196520264633 rfl (by decide) lenOut_c_20
private def s0Out_21 : List Int := [535560371408791, 535618802432972, 535687210193030, 535763730547522, 535846390044456, 535933182578981, 536022142215980, 536111410250713, 536199295393982, 536284326679874, 536365299168762, 536441312682160, 536511803655130, 536576569798993, 536635786755131, 536690015454776]
private lemma lenOut_c_21 : allPos s0Out_21 = true ∧ sumCellLen512 true 336 s0Out_21 ≤ 105279749582512 := by decide +kernel
private lemma lenOut_i_21 : ∫ u in ((2 * (336 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105279749582512 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_21 336 352 105279749582512 rfl (by decide) lenOut_c_21
private def s0Out_22 : List Int := [536740198612772, 536787644781117, 536833998696493, 536881197245341, 536931411150299, 536986973354435, 537050295941570, 537123778221829, 537209709294319, 537310168974668, 537426931439879, 537561376282472, 537714411826936, 537886415460020, 538077195269141, 538285976387496]
private lemma lenOut_c_22 : allPos s0Out_22 = true ∧ sumCellLen512 true 352 s0Out_22 ≤ 105506798401717 := by decide +kernel
private lemma lenOut_i_22 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((368 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105506798401717 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_22 352 368 105506798401717 rfl (by decide) lenOut_c_22
private def s0Out_23 : List Int := [538511414095911, 538751633986775, 539004297515435, 539266689277349, 539535820617090, 539808542947166, 540081663594466, 540352057160123, 540616766210354, 540873086436574, 541118633010754, 541351386477595, 541569717988213, 541772394888835, 541958568624879, 542127747651170]
private lemma lenOut_c_23 : allPos s0Out_23 = true ∧ sumCellLen512 true 368 s0Out_23 ≤ 106118194720322 := by decide +kernel
private lemma lenOut_i_23 : ∫ u in ((2 * (368 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106118194720322 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_23 368 384 106118194720322 rfl (by decide) lenOut_c_23
private lemma p_0_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211394838018473 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_16 lenOut_i_17
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210871982577161 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_18 lenOut_i_19
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210476269847145 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_20 lenOut_i_21
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211624993122039 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_22 lenOut_i_23
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422266820595634 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422101262969184 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partC : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (844368083564818 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
