module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixDistBase

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0In_0 : List Int := [118555112122802, 118510270863386, 118420834500369, 118287293146583, 118110376501748, 117891047363975, 117630493103367, 117330115201588, 116991516986225, 116616489709786, 116206997143464, 115765158873717, 115293232504523, 114793594980907, 114268723258965, 113721174553718]
private lemma lenIn_c_0 : allPos s0In_0 = true ∧ sumCellLen512 false 0 s0In_0 ≤ 22931660536732 := by decide +kernel
private lemma lenIn_i_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((16 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (22931660536732 : ℝ) / scaleR := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat] using
    int_norm_strandVel_chunk_le_of_bound_512 false s0In_0 0 16 22931660536732 rfl (by decide) lenIn_c_0
private def s0In_1 : List Int := [113153566399594, 112568556758076, 111968824403501, 111357049811116, 110735896761209, 110107994859574, 109475923158253, 108842195040919, 108209244515431, 107579414032244, 106954943921169, 106337963512287, 105730483978435, 105134392909010, 104551450596381, 103983287989253]
private lemma lenIn_c_1 : allPos s0In_1 = true ∧ sumCellLen512 false 16 s0In_1 ≤ 21315555874302 := by decide +kernel
private lemma lenIn_i_1 : ∫ u in ((2 * (16 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (21315555874302 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_1 16 32 21315555874302 rfl (by decide) lenIn_c_1
private def s0In_2 : List Int := [103431406242020, 102897177764345, 102381848654254, 101886542379102, 101412264552404, 100959908642405, 100530262438804, 100124015098297, 99741764587432, 99384025342553, 99051235970261, 98743766820054, 98461927269648, 98205972576858, 97976110165085, 97772505226424]
private lemma lenIn_c_2 : allPos s0In_2 = true ∧ sumCellLen512 false 32 s0In_2 ≤ 19674384848511 := by decide +kernel
private lemma lenIn_i_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((48 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (19674384848511 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_2 32 48 19674384848511 rfl (by decide) lenIn_c_2
private def s0In_3 : List Int := [97595285542920, 97444545445010, 97320348844896, 97222731301841, 97151701095332, 97107239301119, 97089298883624, 97097802836028, 97132641416437, 97193668544395, 97280697437450, 97393495580982, 97531779136872, 97695206908205, 97883373986436, 98095805215781]
private lemma lenIn_c_3 : allPos s0In_3 = true ∧ sumCellLen512 false 48 s0In_3 ≤ 19125486408412 := by decide +kernel
private lemma lenIn_i_3 : ∫ u in ((2 * (48 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (19125486408412 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_3 48 64 19125486408412 rfl (by decide) lenIn_c_3
private def s0In_4 : List Int := [98331948615575, 98591168906744, 98872741290457, 99175845628218, 99499561171623, 99842861985866, 100204613206123, 100583568257497, 100978367159181, 101387536020920, 101809487825101, 102242524570962, 102684840838903, 103134528812201, 103589584771868, 104047917057697]
private lemma lenIn_c_4 : allPos s0In_4 = true ∧ sumCellLen512 false 64 s0In_4 ≤ 19821874299298 := by decide +kernel
private lemma lenIn_i_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((80 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (19821874299298 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_4 64 80 19821874299298 rfl (by decide) lenIn_c_4
private def s0In_5 : List Int := [104507355464700, 104965662020820, 105420543067880, 105869662545271, 106310656353505, 106741147654785, 107158762949159, 107561148748673, 107945988658435, 108311020662894, 108654054407694, 108972988263989, 109265825960330, 109530692570072, 109765849648444, 109969709321954]
private lemma lenIn_c_5 : allPos s0In_5 = true ∧ sumCellLen512 false 80 s0In_5 ≤ 21122397766425 := by decide +kernel
private lemma lenIn_i_5 : ∫ u in ((2 * (80 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (21122397766425 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_5 80 96 21122397766425 rfl (by decide) lenIn_c_5
private def s0In_6 : List Int := [110140847145596, 110278013558331, 110380143785419, 110446366056619, 110476008031581, 110468601348295, 110423884235970, 110341802160430, 110222506497043, 110066351254002, 109873887895187, 109645858338782, 109383186232403, 109086966629749, 108758454215031, 108399050241372]
private lemma lenIn_c_6 : allPos s0In_6 = true ∧ sumCellLen512 false 96 s0In_6 ≤ 21581819795498 := by decide +kernel
private lemma lenIn_i_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((112 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (21581819795498 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_6 96 112 21581819795498 rfl (by decide) lenIn_c_6
private def s0In_7 : List Int := [108010288366365, 107593819581896, 107151396447126, 106684856841017, 106196107455952, 105687107255387, 105159851116393, 104616353872878, 104058634967181, 103488703905845, 102908546701743, 102320113467921, 101725307309294, 101125974638045, 100523897015550, 99920784600189]
private lemma lenIn_c_7 : allPos s0In_7 = true ∧ sumCellLen512 false 112 s0In_7 ≤ 20462433983421 := by decide +kernel
private lemma lenIn_i_7 : ∫ u in ((2 * (112 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (20462433983421 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_7 112 128 20462433983421 rfl (by decide) lenIn_c_7
private def s0In_8 : List Int := [99318271255782, 98717911350012, 98121178246658, 97529464470180, 96944083496027, 96366273095487, 95797200140286, 95237966750038, 94689617644071, 94153148539963, 93629515423360, 93119644497847, 92624442610325, 92144807936210, 91681640700194, 91235853703232]
private lemma lenIn_c_8 : allPos s0In_8 = true ∧ sumCellLen512 false 128 s0In_8 ≤ 18672426334119 := by decide +kernel
private lemma lenIn_i_8 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((144 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18672426334119 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_8 128 144 18672426334119 rfl (by decide) lenIn_c_8
private def s0In_9 : List Int := [90808382423463, 90400194459704, 90012298090714, 89645749730585, 89301660073115, 88981198732568, 88685597208268, 88416150023045, 88174213912948, 87961204975489, 87778593717905, 87627897982657, 87510673766635, 87428503989819, 87382985310919, 87375713126864]
private lemma lenIn_c_9 : allPos s0In_9 = true ∧ sumCellLen512 false 144 s0In_9 ≤ 17398241629786 := by decide +kernel
private lemma lenIn_i_9 : ∫ u in ((2 * (144 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (17398241629786 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_9 144 160 17398241629786 rfl (by decide) lenIn_c_9
private def s0In_10 : List Int := [87408264933089, 87482182257665, 87598951415534, 87759983357682, 87966592912186, 88219977730980, 88521197264191, 88871152086187, 89270563890968, 89719956461587, 90219637898924, 90769684369858, 91369925606076, 92019932352447, 92719005930559, 93466170049208]
private lemma lenIn_c_10 : allPos s0In_10 = true ∧ sumCellLen512 false 160 s0In_10 ≤ 17593278712128 := by decide +kernel
private lemma lenIn_i_10 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((176 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (17593278712128 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_10 160 176 17593278712128 rfl (by decide) lenIn_c_10
private def s0In_11 : List Int := [94260164961186, 95099444034995, 95982172782153, 96906230355782, 97869213514250, 98868443024515, 99900972463009, 100963599357469, 102052878598727, 103165138039464, 104296496183090, 105442881853298, 106600055720783, 107763633549005, 108929111005859, 110091889872598]
private lemma lenIn_c_11 : allPos s0In_11 = true ∧ sumCellLen512 false 176 s0In_11 ≤ 19984176426351 := by decide +kernel
private lemma lenIn_i_11 : ∫ u in ((2 * (176 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (19984176426351 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_11 176 192 19984176426351 rfl (by decide) lenIn_c_11
private def s0In_12 : List Int := [111247305465315, 112390655069493, 113517227173221, 114622331271449, 115701328002369, 116749659367574, 117762878781081, 118736680688574, 119666929497529, 120549687561914, 121381241970655, 122158129899245, 122877162295823, 123535445689137, 124130401924282, 124659785652872]
private lemma lenIn_c_12 : allPos s0In_12 = true ∧ sumCellLen512 false 192 s0In_12 ≤ 23315796891056 := by decide +kernel
private lemma lenIn_i_12 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((208 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (23315796891056 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_12 192 208 23315796891056 rfl (by decide) lenIn_c_12
private def s0In_13 : List Int := [125121699428108, 125514606279639, 125837339670103, 126089110762478, 126269512955723, 126378523674367, 126416503425942, 126384192167506, 126282703049142, 126113513627359, 125878454664814, 125579696653956, 125219734221851, 124801368589657, 124327688274395, 123802048231946]
private lemma lenIn_c_13 : allPos s0In_13 = true ∧ sumCellLen512 false 208 s0In_13 ≤ 24669522820274 := by decide +kernel
private lemma lenIn_i_13 : ∫ u in ((2 * (208 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (24669522820274 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_13 208 224 24669522820274 rfl (by decide) lenIn_c_13
private def s0In_14 : List Int := [123228047648383, 122609506592055, 121950441741216, 121255041401644, 120527640024792, 119772692431794, 118994747939489, 118198424574091, 117388383545803, 116569304142870, 115745859188534, 114922691187349, 114104389270999, 113295467036119, 112500341350311, 111723312186155]
private lemma lenIn_c_14 : allPos s0In_14 = true ∧ sumCellLen512 false 224 s0In_14 ≤ 23108224482192 := by decide +kernel
private lemma lenIn_i_14 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((240 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (23108224482192 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_14 224 240 23108224482192 rfl (by decide) lenIn_c_14
private def s0In_15 : List Int := [110968543528155, 110240045383581, 109541656916452, 108877030712673, 108249618176907, 107662656053913, 107119154063235, 106621883632622, 106173367713834, 105775871664912, 105431395182822, 105141665272911, 104908130242701, 104731954710213, 104614015618940, 104554899253822]
private lemma lenIn_c_15 : allPos s0In_15 = true ∧ sumCellLen512 false 240 s0In_15 ≤ 20995224050100 := by decide +kernel
private lemma lenIn_i_15 : ∫ u in ((2 * (240 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (20995224050100 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_15 240 256 20995224050100 rfl (by decide) lenIn_c_15
private lemma p_0_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (44247216411034 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_0 lenIn_i_1
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (38799871256923 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_2 lenIn_i_3
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (40944272065723 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_4 lenIn_i_5
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (42044253778919 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_6 lenIn_i_7
  convert h using 1; ring
private lemma p_0_8 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (36070667963905 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_8 lenIn_i_9
  convert h using 1; ring
private lemma p_0_10 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37577455138479 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_10 lenIn_i_11
  convert h using 1; ring
private lemma p_0_12 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (47985319711330 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_12 lenIn_i_13
  convert h using 1; ring
private lemma p_0_14 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (44103448532292 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_14 lenIn_i_15
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (83047087667957 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (82988525844642 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_4 p_0_6
  convert h using 1; ring
private lemma p_1_4 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (73648123102384 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_8 p_0_10
  convert h using 1; ring
private lemma p_1_6 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (92088768243622 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_12 p_0_14
  convert h using 1; ring
private lemma p_2_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (166035613512599 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_0 p_1_2
  convert h using 1; ring
private lemma p_2_2 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (165736891346006 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_4 p_1_6
  convert h using 1; ring
lemma strandLen_in_partA : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (331772504858605 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_2_0 p_2_2
  convert h using 1; ring

end TightKnotC22b
