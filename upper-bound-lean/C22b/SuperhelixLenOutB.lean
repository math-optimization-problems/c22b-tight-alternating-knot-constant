module

public import C22b.SuperhelixLenBase

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_8 : List Int := [542127747651170, 541958568624879, 541772394888836, 541569717988213, 541351386477595, 541118633010754, 540873086436572, 540616766210355, 540352057160123, 540081663594467, 539808542947166, 539535820617090, 539266689277349, 539004297515436, 538751633986775, 538511414095912]
private lemma lenOut_c_8 : allPos s0Out_8 = true ∧ sumCellLen true 512 128 s0Out_8 ≤ 106117920686499 := by decide
private lemma lenOut_i_8 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((144 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106117920686499 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_8 128 144 106117920686499 rfl lenOut_c_8
private def s0Out_9 : List Int := [538285976387495, 538077195269142, 537886415460022, 537714411826931, 537561376282471, 537426931439879, 537310168974669, 537209709294319, 537123778221828, 537050295941571, 536986973354435, 536931411150297, 536881197245340, 536833998696494, 536787644781114, 536740198612773]
private lemma lenOut_c_9 : allPos s0Out_9 = true ∧ sumCellLen true 512 144 s0Out_9 ≤ 105507134425354 := by decide
private lemma lenOut_i_9 : ∫ u in ((2 * (144 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105507134425354 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_9 144 160 105507134425354 rfl lenOut_c_9
private def s0Out_10 : List Int := [536690015454772, 536635786755130, 536576569798992, 536511803655127, 536441312682159, 536365299168761, 536284326679875, 536199295393985, 536111410250712, 536022142215980, 535933182578980, 535846390044456, 535763730547518, 535687210193032, 535618802432970, 535560371408792]
private lemma lenOut_c_10 : allPos s0Out_10 = true ∧ sumCellLen true 512 160 s0Out_10 ≤ 105280730749963 := by decide
private lemma lenOut_i_10 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((176 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105280730749963 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_10 160 176 105280730749963 rfl lenOut_c_10
private def s0Out_11 : List Int := [535513594170176, 535479885094998, 535460326206971, 535455607173390, 535465978595028, 535491221805095, 535530637829224, 535583057453290, 535646873502368, 535720095442236, 535800425264989, 535885352316080, 535972263327805, 536058562549630, 536141795660502, 536219770297992]
private lemma lenOut_c_11 : allPos s0Out_11 = true ∧ sumCellLen true 512 176 s0Out_11 ≤ 105198286590847 := by decide
private lemma lenOut_i_11 : ∫ u in ((2 * (176 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105198286590847 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_11 176 192 105198286590847 rfl lenOut_c_11
private def s0Out_12 : List Int := [536290665688779, 536353124139644, 536406318063485, 536449987724396, 536484446841339, 536510555398117, 536529661249779, 536543514187159, 536554157861234, 536563806271072, 536574712339136, 536589036431052, 536608722547844, 536635389368101, 536670242373135, 536714011997936]
private lemma lenOut_c_12 : allPos s0Out_12 = true ∧ sumCellLen true 512 192 s0Out_12 ≤ 105358123157735 := by decide
private lemma lenOut_i_12 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((208 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105358123157735 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_12 192 208 105358123157735 rfl lenOut_c_12
private def s0Out_13 : List Int := [536766921148578, 536828683589909, 536898532725303, 536975278300845, 537057386717675, 537143079100078, 537230440180146, 537317530531646, 537402494754516, 537483658856853, 537559611213036, 537629262965488, 537691885423575, 537747123743188, 537794987800988, 537835822601843]
private lemma lenOut_c_13 : allPos s0Out_13 = true ∧ sumCellLen true 512 208 s0Out_13 ≤ 105515596095504 := by decide
private lemma lenOut_i_13 : ∫ u in ((2 * (208 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105515596095504 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_13 208 224 105515596095504 rfl lenOut_c_13
private def s0Out_14 : List Int := [537870261697740, 537899167907308, 537923566085486, 537944572803185, 537963327572730, 537980929731134, 537998384318947, 538016559340649, 538036155741781, 538057690391786, 538081491400836, 538107704315264, 538136307171455, 538167132076143, 538199890907410, 538234202860264]
private lemma lenOut_c_14 : allPos s0Out_14 = true ∧ sumCellLen true 512 224 s0Out_14 ≤ 105653001956965 := by decide
private lemma lenOut_i_14 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((240 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105653001956965 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_14 224 240 105653001956965 rfl lenOut_c_14
private def s0Out_15 : List Int := [538269621847640, 538305662145518, 538341821099320, 538377598135111, 538412509727307, 538446100331855, 538477949603699, 538507676451403, 538534940639742, 538559442719301, 538580923034228, 538599160445870, 538613971229904, 538625208391022, 538632761434262, 538636556473053]
private lemma lenOut_c_15 : allPos s0Out_15 = true ∧ sumCellLen true 512 240 s0Out_15 ≤ 105741949157806 := by decide
private lemma lenOut_i_15 : ∫ u in ((2 * (240 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105741949157806 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_15 240 256 105741949157806 rfl lenOut_c_15
private lemma p_0_0 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211625055111853 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_8 lenOut_i_9
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210479017340810 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_10 lenOut_i_11
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210873719253239 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_12 lenOut_i_13
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211394951114771 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_14 lenOut_i_15
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422104072452663 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422268670368010 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partB : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (844372742820673 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
