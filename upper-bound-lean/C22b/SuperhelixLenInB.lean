module

public import C22b.SuperhelixLenBase

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0In_10 : List Int := [94816797582683, 94853109657306, 94921551834152, 95014211392834, 95120312691823, 95227426390482, 95322898714690, 95395336662727, 95435959746247, 95439633279016, 95405436521520, 95336684914680, 95240405074310, 95126337944272, 95005606975199, 94889228590495]
private lemma lenIn_c_10 : allPos s0In_10 = true ∧ sumCellLen false 320 160 s0In_10 ≤ 29900318098451 := by decide
private lemma lenIn_i_10 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((176 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29900318098451 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_10 160 176 29900318098451 rfl lenIn_c_10
private def s0In_11 : List Int := [94786661488111, 94704591291824, 94646127292305, 94610544834773, 94593636785786, 94588643027965, 94587621214421, 94583027873288, 94569222047911, 94543603017701, 94507154240977, 94464276489997, 94421930862302, 94388248110797, 94370867172688, 94375322219183]
private lemma lenIn_c_11 : allPos s0In_11 = true ∧ sumCellLen false 320 176 s0In_11 ≤ 29708063520810 := by decide
private lemma lenIn_i_11 : ∫ u in ((2 * (176 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29708063520810 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_11 176 192 29708063520810 rfl lenIn_c_11
private def s0In_12 : List Int := [94403793025932, 94454468053689, 94521654611176, 94596627072975, 94669060252592, 94728779883012, 94767499648452, 94780217303385, 94766010101527, 94728087682152, 94673104602596, 94609876262475, 94547753557535, 94494971849290, 94457287314076, 94437149312896]
private lemma lenIn_c_12 : allPos s0In_12 = true ∧ sumCellLen false 320 192 s0In_12 ≤ 29726339513528 := by decide
private lemma lenIn_i_12 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((208 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29726339513528 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_12 192 208 29726339513528 rfl lenIn_c_12
private def s0In_13 : List Int := [94433544537884, 94442511042374, 94458186910714, 94474157121731, 94484813282792, 94486452468289, 94477908215160, 94460612369651, 94438107494976, 94415140688263, 94396548915542, 94386178662121, 94386063984488, 94396022696153, 94413735446894, 94435267970737]
private lemma lenIn_c_13 : allPos s0In_13 = true ∧ sumCellLen false 320 208 s0In_13 ≤ 29673776593279 := by decide
private lemma lenIn_i_13 : ∫ u in ((2 * (208 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29673776593279 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_13 208 224 29673776593279 rfl lenIn_c_13
private def s0In_14 : List Int := [94455905386291, 94471108278294, 94477384833501, 94472902958421, 94457732428645, 94433693348359, 94403873474610, 94371944193947, 94341439245910, 94315155847470, 94294797793511, 94280915311896, 94273122861596, 94270510928914, 94272125929061, 94277382618269]
private lemma lenIn_c_14 : allPos s0In_14 = true ∧ sumCellLen false 320 224 s0In_14 ≤ 29651097037268 := by decide
private lemma lenIn_i_14 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((240 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29651097037268 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_14 224 240 29651097037268 rfl lenIn_c_14
private def s0In_15 : List Int := [94286297385604, 94299481943755, 94317902381692, 94342472021637, 94373592346808, 94410773117873, 94452446464913, 94496044033296, 94538341987655, 94576011056170, 94606253993593, 94627384325561, 94639205730720, 94643090881123, 94641723896034, 94638547148479]
private lemma lenIn_c_15 : allPos s0In_15 = true ∧ sumCellLen false 320 240 s0In_15 ≤ 29690547082156 := by decide
private lemma lenIn_i_15 : ∫ u in ((2 * (240 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29690547082156 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_15 240 256 29690547082156 rfl lenIn_c_15
private def s0In_16 : List Int := [94637023219925, 94639869695264, 94648436883823, 94662373059761, 94679663557813, 94697051170959, 94710762142182, 94717392000179, 94714763817168, 94702568414597, 94682634427590, 94658749882962, 94636051444024, 94620092235813, 94615772544486, 94626352395330]
private lemma lenIn_c_16 : allPos s0In_16 = true ∧ sumCellLen false 320 256 s0In_16 ≤ 29745007032296 := by decide
private lemma lenIn_i_16 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((272 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29745007032296 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_16 256 272 29745007032296 rfl lenIn_c_16
private def s0In_17 : List Int := [94652752682187, 94693294663645, 94743938692151, 94798980930159, 94852072643941, 94897359601697, 94930512987063, 94949444117011, 94954559815308, 94948510889972, 94935492877156, 94920253054208, 94907019980977, 94898587939189, 94895755131932, 94897238320448]
private lemma lenIn_c_17 : allPos s0In_17 = true ∧ sumCellLen false 320 272 s0In_17 ≤ 29808382125846 := by decide
private lemma lenIn_i_17 : ∫ u in ((2 * (272 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29808382125846 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_17 272 288 29808382125846 rfl lenIn_c_17
private def s0In_18 : List Int := [94900083268281, 94900481020911, 94894807615620, 94880649931610, 94857576896191, 94827466114127, 94794291301697, 94763394464965, 94740381435604, 94729864622498, 94734315357427, 94753274116378, 94783104597434, 94817378564045, 94847858177249, 94865920446775]
private lemma lenIn_c_18 : allPos s0In_18 = true ∧ sumCellLen false 320 288 s0In_18 ≤ 29792146140659 := by decide
private lemma lenIn_i_18 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((304 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29792146140659 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_18 288 304 29792146140659 rfl lenIn_c_18
private def s0In_19 : List Int := [94864167085494, 94837906230930, 94786198970732, 94712239088774, 94622966146818, 94527969830566, 94437888765197, 94362605446966, 94309571687104, 94282566417182, 94281104665590, 94300602705638, 94333277084936, 94369628699517, 94400252935595, 94417643588460]
private lemma lenIn_c_19 : allPos s0In_19 = true ∧ sumCellLen false 320 304 s0In_19 ≤ 29689034735018 := by decide
private lemma lenIn_i_19 : ∫ u in ((2 * (304 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29689034735018 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_19 304 320 29689034735018 rfl lenIn_c_19
private lemma p_0_0 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59608381619261 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_10 lenIn_i_11
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59400116106807 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_12 lenIn_i_13
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59341644119424 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_14 lenIn_i_15
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59553389158142 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_16 lenIn_i_17
  convert h using 1; ring
private lemma p_0_8 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59481180875677 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_18 lenIn_i_19
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (119008497726068 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (118895033277566 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_4 p_0_6
  convert h using 1; ring
private lemma p_2_0 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (237903531003634 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_0 p_1_2
  convert h using 1; ring
lemma strandLen_in_partB : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (297384711879311 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_2_0 p_0_8
  convert h using 1; ring

end TightKnotC22b
