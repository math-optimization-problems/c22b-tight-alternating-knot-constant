module

public import C22b.SuperhelixLenBase

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_16 : List Int := [538636556473053, 538632761434262, 538625208391022, 538613971229904, 538599160445870, 538580923034229, 538559442719302, 538534940639742, 538507676451403, 538477949603699, 538446100331855, 538412509727307, 538377598135111, 538341821099321, 538305662145518, 538269621847642]
private lemma lenOut_c_16 : allPos s0Out_16 = true ∧ sumCellLen true 512 256 s0Out_16 ≤ 105741949157806 := by decide
private lemma lenOut_i_16 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((272 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105741949157806 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_16 256 272 105741949157806 rfl lenOut_c_16
private def s0Out_17 : List Int := [538234202860264, 538199890907410, 538167132076144, 538136307171456, 538107704315264, 538081491400836, 538057690391786, 538036155741782, 538016559340650, 537998384318946, 537980929731133, 537963327572730, 537944572803186, 537923566085485, 537899167907308, 537870261697739]
private lemma lenOut_c_17 : allPos s0Out_17 = true ∧ sumCellLen true 512 272 s0Out_17 ≤ 105653001956965 := by decide
private lemma lenOut_i_17 : ∫ u in ((2 * (272 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105653001956965 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_17 272 288 105653001956965 rfl lenOut_c_17
private def s0Out_18 : List Int := [537835822601844, 537794987800988, 537747123743189, 537691885423573, 537629262965488, 537559611213036, 537483658856854, 537402494754516, 537317530531646, 537230440180147, 537143079100078, 537057386717675, 536975278300843, 536898532725303, 536828683589908, 536766921148578]
private lemma lenOut_c_18 : allPos s0Out_18 = true ∧ sumCellLen true 512 288 s0Out_18 ≤ 105515596095504 := by decide
private lemma lenOut_i_18 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((304 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105515596095504 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_18 288 304 105515596095504 rfl lenOut_c_18
private def s0Out_19 : List Int := [536714011997936, 536670242373136, 536635389368101, 536608722547843, 536589036431053, 536574712339135, 536563806271072, 536554157861233, 536543514187158, 536529661249780, 536510555398117, 536484446841339, 536449987724396, 536406318063484, 536353124139645, 536290665688779]
private lemma lenOut_c_19 : allPos s0Out_19 = true ∧ sumCellLen true 512 304 s0Out_19 ≤ 105358123157735 := by decide
private lemma lenOut_i_19 : ∫ u in ((2 * (304 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105358123157735 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_19 304 320 105358123157735 rfl lenOut_c_19
private def s0Out_20 : List Int := [536219770297993, 536141795660502, 536058562549630, 535972263327804, 535885352316081, 535800425264989, 535720095442235, 535646873502370, 535583057453290, 535530637829225, 535491221805094, 535465978595031, 535455607173391, 535460326206970, 535479885095003, 535513594170177]
private lemma lenOut_c_20 : allPos s0Out_20 = true ∧ sumCellLen true 512 320 s0Out_20 ≤ 105198286590849 := by decide
private lemma lenOut_i_20 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((336 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105198286590849 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_20 320 336 105198286590849 rfl lenOut_c_20
private def s0Out_21 : List Int := [535560371408793, 535618802432969, 535687210193034, 535763730547517, 535846390044458, 535933182578979, 536022142215980, 536111410250712, 536199295393984, 536284326679875, 536365299168761, 536441312682160, 536511803655128, 536576569798992, 536635786755122, 536690015454773]
private lemma lenOut_c_21 : allPos s0Out_21 = true ∧ sumCellLen true 512 336 s0Out_21 ≤ 105280730749964 := by decide
private lemma lenOut_i_21 : ∫ u in ((2 * (336 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105280730749964 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_21 336 352 105280730749964 rfl lenOut_c_21
private def s0Out_22 : List Int := [536740198612772, 536787644781116, 536833998696496, 536881197245341, 536931411150298, 536986973354436, 537050295941571, 537123778221827, 537209709294319, 537310168974669, 537426931439878, 537561376282471, 537714411826931, 537886415460023, 538077195269144, 538285976387495]
private lemma lenOut_c_22 : allPos s0Out_22 = true ∧ sumCellLen true 512 352 s0Out_22 ≤ 105507134425354 := by decide
private lemma lenOut_i_22 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((368 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (105507134425354 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_22 352 368 105507134425354 rfl lenOut_c_22
private def s0Out_23 : List Int := [538511414095912, 538751633986775, 539004297515436, 539266689277351, 539535820617089, 539808542947167, 540081663594471, 540352057160126, 540616766210356, 540873086436572, 541118633010754, 541351386477597, 541569717988213, 541772394888838, 541958568624879, 542127747651170]
private lemma lenOut_c_23 : allPos s0Out_23 = true ∧ sumCellLen true 512 368 s0Out_23 ≤ 106117920686500 := by decide
private lemma lenOut_i_23 : ∫ u in ((2 * (368 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (106117920686500 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound true (by decide : 0 < 512) s0Out_23 368 384 106117920686500 rfl lenOut_c_23
private lemma p_0_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211394951114771 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_16 lenOut_i_17
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210873719253239 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_18 lenOut_i_19
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (210479017340813 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_20 lenOut_i_21
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (211625055111854 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_22 lenOut_i_23
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422268670368010 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (422104072452667 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partC : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (844372742820677 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
