module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixLenOutC

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_8 : List Int := [542127747651170, 541958568624879, 541772394888835, 541569717988213, 541351386477595, 541118633010754, 540873086436574, 540616766210354, 540352057160123, 540081663594466, 539808542947166, 539535820617090, 539266689277349, 539004297515435, 538751633986775, 538511414095911]
private lemma lenOut_c_8 : allPos s0Out_8 = true ∧ sumCellLen512 true 128 s0Out_8 ≤ 106118194720322 := by decide +kernel
private lemma lenOut_i_8 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((144 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106118194720322 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_8 128 144 106118194720322 rfl (by decide) lenOut_c_8
private def s0Out_9 : List Int := [538285976387496, 538077195269141, 537886415460020, 537714411826936, 537561376282472, 537426931439879, 537310168974668, 537209709294319, 537123778221829, 537050295941570, 536986973354435, 536931411150299, 536881197245341, 536833998696493, 536787644781117, 536740198612772]
private lemma lenOut_c_9 : allPos s0Out_9 = true ∧ sumCellLen512 true 144 s0Out_9 ≤ 105506798401717 := by decide +kernel
private lemma lenOut_i_9 : ∫ u in ((2 * (144 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105506798401717 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_9 144 160 105506798401717 rfl (by decide) lenOut_c_9
private def s0Out_10 : List Int := [536690015454776, 536635786755131, 536576569798993, 536511803655130, 536441312682160, 536365299168762, 536284326679874, 536199295393982, 536111410250713, 536022142215980, 535933182578981, 535846390044456, 535763730547522, 535687210193030, 535618802432972, 535560371408791]
private lemma lenOut_c_10 : allPos s0Out_10 = true ∧ sumCellLen512 true 160 s0Out_10 ≤ 105279749582512 := by decide +kernel
private lemma lenOut_i_10 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((176 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105279749582512 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_10 160 176 105279749582512 rfl (by decide) lenOut_c_10
private def s0Out_11 : List Int := [535513594170176, 535479885094997, 535460326206975, 535455607173387, 535465978595030, 535491221805095, 535530637829226, 535583057453295, 535646873502369, 535720095442233, 535800425264992, 535885352316081, 535972263327806, 536058562549628, 536141795660502, 536219770297994]
private lemma lenOut_c_11 : allPos s0Out_11 = true ∧ sumCellLen512 true 176 s0Out_11 ≤ 105196520264633 := by decide +kernel
private lemma lenOut_i_11 : ∫ u in ((2 * (176 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105196520264633 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_11 176 192 105196520264633 rfl (by decide) lenOut_c_11
private def s0Out_12 : List Int := [536290665688777, 536353124139643, 536406318063486, 536449987724398, 536484446841339, 536510555398116, 536529661249777, 536543514187157, 536554157861232, 536563806271071, 536574712339137, 536589036431051, 536608722547843, 536635389368106, 536670242373135, 536714011997936]
private lemma lenOut_c_12 : allPos s0Out_12 = true ∧ sumCellLen512 true 192 s0Out_12 ≤ 105356944305393 := by decide +kernel
private lemma lenOut_i_12 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((208 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105356944305393 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_12 192 208 105356944305393 rfl (by decide) lenOut_c_12
private def s0Out_13 : List Int := [536766921148581, 536828683589909, 536898532725308, 536975278300841, 537057386717672, 537143079100080, 537230440180145, 537317530531646, 537402494754515, 537483658856852, 537559611213035, 537629262965488, 537691885423579, 537747123743192, 537794987800988, 537835822601844]
private lemma lenOut_c_13 : allPos s0Out_13 = true ∧ sumCellLen512 true 208 s0Out_13 ≤ 105515038271768 := by decide +kernel
private lemma lenOut_i_13 : ∫ u in ((2 * (208 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105515038271768 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_13 208 224 105515038271768 rfl (by decide) lenOut_c_13
private def s0Out_14 : List Int := [537870261697739, 537899167907309, 537923566085481, 537944572803186, 537963327572732, 537980929731134, 537998384318946, 538016559340649, 538036155741780, 538057690391786, 538081491400837, 538107704315264, 538136307171451, 538167132076145, 538199890907412, 538234202860266]
private lemma lenOut_c_14 : allPos s0Out_14 = true ∧ sumCellLen512 true 224 s0Out_14 ≤ 105652868687102 := by decide +kernel
private lemma lenOut_i_14 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((240 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105652868687102 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_14 224 240 105652868687102 rfl (by decide) lenOut_c_14
private def s0Out_15 : List Int := [538269621847644, 538305662145518, 538341821099321, 538377598135111, 538412509727307, 538446100331855, 538477949603698, 538507676451401, 538534940639744, 538559442719302, 538580923034229, 538599160445872, 538613971229904, 538625208391022, 538632761434260, 538636556473053]
private lemma lenOut_c_15 : allPos s0Out_15 = true ∧ sumCellLen512 true 240 s0Out_15 ≤ 105741969331371 := by decide +kernel
private lemma lenOut_i_15 : ∫ u in ((2 * (240 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105741969331371 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_15 240 256 105741969331371 rfl (by decide) lenOut_c_15
private lemma p_0_0 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211624993122039 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_8 lenOut_i_9
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210476269847145 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_10 lenOut_i_11
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210871982577161 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_12 lenOut_i_13
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211394838018473 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_14 lenOut_i_15
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422101262969184 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422266820595634 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partB : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (844368083564818 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
