module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixDistBase

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0In_0 : List Int := [104554899253822, 104614015618940, 104731954710213, 104908130242701, 105141665272911, 105431395182822, 105775871664912, 106173367713834, 106621883632622, 107119154063235, 107662656053913, 108249618176907, 108877030712673, 109541656916452, 110240045383581, 110968543528155]
private lemma lenIn_c_0 : allPos s0In_0 = true ∧ sumCellLen512 false 256 s0In_0 ≤ 20995224050100 := by decide +kernel
private lemma lenIn_i_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((272 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (20995224050100 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_0 256 272 20995224050100 rfl (by decide) lenIn_c_0
private def s0In_1 : List Int := [111723312186155, 112500341350311, 113295467036119, 114104389270999, 114922691187349, 115745859188534, 116569304142870, 117388383545803, 118198424574091, 118994747939489, 119772692431794, 120527640024792, 121255041401644, 121950441741216, 122609506592055, 123228047648383]
private lemma lenIn_c_1 : allPos s0In_1 = true ∧ sumCellLen512 false 272 s0In_1 ≤ 23108224482192 := by decide +kernel
private lemma lenIn_i_1 : ∫ u in ((2 * (272 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (23108224482192 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_1 272 288 23108224482192 rfl (by decide) lenIn_c_1
private def s0In_2 : List Int := [123802048231946, 124327688274395, 124801368589657, 125219734221851, 125579696653956, 125878454664814, 126113513627359, 126282703049142, 126384192167506, 126416503425942, 126378523674367, 126269512955723, 126089110762478, 125837339670103, 125514606279639, 125121699428108]
private lemma lenIn_c_2 : allPos s0In_2 = true ∧ sumCellLen512 false 288 s0In_2 ≤ 24669522820274 := by decide +kernel
private lemma lenIn_i_2 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((304 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (24669522820274 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_2 288 304 24669522820274 rfl (by decide) lenIn_c_2
private def s0In_3 : List Int := [124659785652872, 124130401924282, 123535445689137, 122877162295823, 122158129899245, 121381241970655, 120549687561914, 119666929497529, 118736680688574, 117762878781081, 116749659367574, 115701328002369, 114622331271449, 113517227173221, 112390655069493, 111247305465315]
private lemma lenIn_c_3 : allPos s0In_3 = true ∧ sumCellLen512 false 304 s0In_3 ≤ 23315796891056 := by decide +kernel
private lemma lenIn_i_3 : ∫ u in ((2 * (304 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (23315796891056 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_3 304 320 23315796891056 rfl (by decide) lenIn_c_3
private def s0In_4 : List Int := [110091889872598, 108929111005859, 107763633549005, 106600055720783, 105442881853298, 104296496183090, 103165138039464, 102052878598727, 100963599357469, 99900972463009, 98868443024515, 97869213514250, 96906230355782, 95982172782153, 95099444034995, 94260164961186]
private lemma lenIn_c_4 : allPos s0In_4 = true ∧ sumCellLen512 false 320 s0In_4 ≤ 19984176426351 := by decide +kernel
private lemma lenIn_i_4 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((336 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (19984176426351 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_4 320 336 19984176426351 rfl (by decide) lenIn_c_4
private def s0In_5 : List Int := [93466170049208, 92719005930559, 92019932352447, 91369925606076, 90769684369858, 90219637898924, 89719956461587, 89270563890968, 88871152086187, 88521197264191, 88219977730980, 87966592912186, 87759983357682, 87598951415534, 87482182257665, 87408264933089]
private lemma lenIn_c_5 : allPos s0In_5 = true ∧ sumCellLen512 false 336 s0In_5 ≤ 17593278712128 := by decide +kernel
private lemma lenIn_i_5 : ∫ u in ((2 * (336 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (17593278712128 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_5 336 352 17593278712128 rfl (by decide) lenIn_c_5
private def s0In_6 : List Int := [87375713126864, 87382985310919, 87428503989819, 87510673766635, 87627897982657, 87778593717905, 87961204975489, 88174213912948, 88416150023045, 88685597208268, 88981198732568, 89301660073115, 89645749730585, 90012298090714, 90400194459704, 90808382423463]
private lemma lenIn_c_6 : allPos s0In_6 = true ∧ sumCellLen512 false 352 s0In_6 ≤ 17398241629786 := by decide +kernel
private lemma lenIn_i_6 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((368 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (17398241629786 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_6 352 368 17398241629786 rfl (by decide) lenIn_c_6
private def s0In_7 : List Int := [91235853703232, 91681640700194, 92144807936210, 92624442610325, 93119644497847, 93629515423360, 94153148539963, 94689617644071, 95237966750038, 95797200140286, 96366273095487, 96944083496027, 97529464470180, 98121178246658, 98717911350012, 99318271255782]
private lemma lenIn_c_7 : allPos s0In_7 = true ∧ sumCellLen512 false 368 s0In_7 ≤ 18672426334119 := by decide +kernel
private lemma lenIn_i_7 : ∫ u in ((2 * (368 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18672426334119 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_7 368 384 18672426334119 rfl (by decide) lenIn_c_7
private def s0In_8 : List Int := [99920784600189, 100523897015550, 101125974638045, 101725307309294, 102320113467921, 102908546701743, 103488703905845, 104058634967181, 104616353872878, 105159851116393, 105687107255387, 106196107455952, 106684856841017, 107151396447126, 107593819581896, 108010288366365]
private lemma lenIn_c_8 : allPos s0In_8 = true ∧ sumCellLen512 false 384 s0In_8 ≤ 20462433983421 := by decide +kernel
private lemma lenIn_i_8 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((400 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (20462433983421 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_8 384 400 20462433983421 rfl (by decide) lenIn_c_8
private def s0In_9 : List Int := [108399050241372, 108758454215031, 109086966629749, 109383186232403, 109645858338782, 109873887895187, 110066351254002, 110222506497043, 110341802160430, 110423884235970, 110468601348295, 110476008031581, 110446366056619, 110380143785419, 110278013558331, 110140847145596]
private lemma lenIn_c_9 : allPos s0In_9 = true ∧ sumCellLen512 false 400 s0In_9 ≤ 21581819795498 := by decide +kernel
private lemma lenIn_i_9 : ∫ u in ((2 * (400 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (21581819795498 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_9 400 416 21581819795498 rfl (by decide) lenIn_c_9
private def s0In_10 : List Int := [109969709321954, 109765849648444, 109530692570072, 109265825960330, 108972988263989, 108654054407694, 108311020662894, 107945988658435, 107561148748673, 107158762949159, 106741147654785, 106310656353505, 105869662545271, 105420543067880, 104965662020820, 104507355464700]
private lemma lenIn_c_10 : allPos s0In_10 = true ∧ sumCellLen512 false 416 s0In_10 ≤ 21122397766425 := by decide +kernel
private lemma lenIn_i_10 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((432 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (21122397766425 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_10 416 432 21122397766425 rfl (by decide) lenIn_c_10
private def s0In_11 : List Int := [104047917057697, 103589584771868, 103134528812201, 102684840838903, 102242524570962, 101809487825101, 101387536020920, 100978367159181, 100583568257497, 100204613206123, 99842861985866, 99499561171623, 99175845628218, 98872741290457, 98591168906744, 98331948615575]
private lemma lenIn_c_11 : allPos s0In_11 = true ∧ sumCellLen512 false 432 s0In_11 ≤ 19821874299298 := by decide +kernel
private lemma lenIn_i_11 : ∫ u in ((2 * (432 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (19821874299298 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_11 432 448 19821874299298 rfl (by decide) lenIn_c_11
private def s0In_12 : List Int := [98095805215781, 97883373986436, 97695206908205, 97531779136872, 97393495580982, 97280697437450, 97193668544395, 97132641416437, 97097802836028, 97089298883624, 97107239301119, 97151701095332, 97222731301841, 97320348844896, 97444545445010, 97595285542920]
private lemma lenIn_c_12 : allPos s0In_12 = true ∧ sumCellLen512 false 448 s0In_12 ≤ 19125486408412 := by decide +kernel
private lemma lenIn_i_12 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((464 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (19125486408412 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_12 448 464 19125486408412 rfl (by decide) lenIn_c_12
private def s0In_13 : List Int := [97772505226424, 97976110165085, 98205972576858, 98461927269648, 98743766820054, 99051235970261, 99384025342553, 99741764587432, 100124015098297, 100530262438804, 100959908642405, 101412264552404, 101886542379102, 102381848654254, 102897177764345, 103431406242020]
private lemma lenIn_c_13 : allPos s0In_13 = true ∧ sumCellLen512 false 464 s0In_13 ≤ 19674384848511 := by decide +kernel
private lemma lenIn_i_13 : ∫ u in ((2 * (464 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (19674384848511 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_13 464 480 19674384848511 rfl (by decide) lenIn_c_13
private def s0In_14 : List Int := [103983287989253, 104551450596381, 105134392909010, 105730483978435, 106337963512287, 106954943921169, 107579414032244, 108209244515431, 108842195040919, 109475923158253, 110107994859574, 110735896761209, 111357049811116, 111968824403501, 112568556758076, 113153566399594]
private lemma lenIn_c_14 : allPos s0In_14 = true ∧ sumCellLen512 false 480 s0In_14 ≤ 21315555874302 := by decide +kernel
private lemma lenIn_i_14 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((496 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (21315555874302 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_14 480 496 21315555874302 rfl (by decide) lenIn_c_14
private def s0In_15 : List Int := [113721174553718, 114268723258965, 114793594980907, 115293232504523, 115765158873717, 116206997143464, 116616489709786, 116991516986225, 117330115201588, 117630493103367, 117891047363975, 118110376501748, 118287293146583, 118420834500369, 118510270863386, 118555112122802]
private lemma lenIn_c_15 : allPos s0In_15 = true ∧ sumCellLen512 false 496 s0In_15 ≤ 22931660536732 := by decide +kernel
private lemma lenIn_i_15 : ∫ u in ((2 * (496 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (22931660536732 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_15 496 512 22931660536732 rfl (by decide) lenIn_c_15
private lemma p_0_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (44103448532292 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_0 lenIn_i_1
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (47985319711330 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_2 lenIn_i_3
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37577455138479 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_4 lenIn_i_5
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (36070667963905 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_6 lenIn_i_7
  convert h using 1; ring
private lemma p_0_8 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (42044253778919 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_8 lenIn_i_9
  convert h using 1; ring
private lemma p_0_10 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (40944272065723 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_10 lenIn_i_11
  convert h using 1; ring
private lemma p_0_12 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (38799871256923 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_12 lenIn_i_13
  convert h using 1; ring
private lemma p_0_14 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (44247216411034 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_14 lenIn_i_15
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (92088768243622 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (73648123102384 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_4 p_0_6
  convert h using 1; ring
private lemma p_1_4 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (82988525844642 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_8 p_0_10
  convert h using 1; ring
private lemma p_1_6 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (83047087667957 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_12 p_0_14
  convert h using 1; ring
private lemma p_2_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (165736891346006 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_0 p_1_2
  convert h using 1; ring
private lemma p_2_2 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (166035613512599 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_4 p_1_6
  convert h using 1; ring
lemma strandLen_in_partB : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (331772504858605 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_2_0 p_2_2
  convert h using 1; ring

end TightKnotC22b
