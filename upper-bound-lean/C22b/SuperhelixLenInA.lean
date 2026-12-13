module

public import C22b.SuperhelixLenBase

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0In_0 : List Int := [94417643588460, 94400252935595, 94369628699517, 94333277084936, 94300602705638, 94281104665590, 94282566417182, 94309571687104, 94362605446966, 94437888765197, 94527969830566, 94622966146818, 94712239088774, 94786198970732, 94837906230930, 94864167085494]
private lemma lenIn_c_0 : allPos s0In_0 = true ∧ sumCellLen false 320 0 s0In_0 ≤ 29689034735018 := by decide
private lemma lenIn_i_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((16 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29689034735018 : ℝ) / scaleR := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat] using
    int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_0 0 16 29689034735018 rfl lenIn_c_0
private def s0In_1 : List Int := [94865920446775, 94847858177249, 94817378564045, 94783104597434, 94753274116378, 94734315357427, 94729864622498, 94740381435604, 94763394464965, 94794291301697, 94827466114127, 94857576896191, 94880649931610, 94894807615618, 94900481020911, 94900083268281]
private lemma lenIn_c_1 : allPos s0In_1 = true ∧ sumCellLen false 320 16 s0In_1 ≤ 29792146140658 := by decide
private lemma lenIn_i_1 : ∫ u in ((2 * (16 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29792146140658 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_1 16 32 29792146140658 rfl lenIn_c_1
private def s0In_2 : List Int := [94897238320448, 94895755131932, 94898587939189, 94907019980977, 94920253054208, 94935492877156, 94948510889972, 94954559815308, 94949444117011, 94930512987063, 94897359601697, 94852072643941, 94798980930159, 94743938692151, 94693294663645, 94652752682187]
private lemma lenIn_c_2 : allPos s0In_2 = true ∧ sumCellLen false 320 32 s0In_2 ≤ 29808382125846 := by decide
private lemma lenIn_i_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((48 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29808382125846 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_2 32 48 29808382125846 rfl lenIn_c_2
private def s0In_3 : List Int := [94626352395330, 94615772544486, 94620092235813, 94636051444025, 94658749882962, 94682634427590, 94702568414597, 94714763817168, 94717392000179, 94710762142182, 94697051170959, 94679663557813, 94662373059761, 94648436883823, 94639869695264, 94637023219925]
private lemma lenIn_c_3 : allPos s0In_3 = true ∧ sumCellLen false 320 48 s0In_3 ≤ 29745007032296 := by decide
private lemma lenIn_i_3 : ∫ u in ((2 * (48 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29745007032296 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_3 48 64 29745007032296 rfl lenIn_c_3
private def s0In_4 : List Int := [94638547148479, 94641723896034, 94643090881123, 94639205730720, 94627384325561, 94606253993593, 94576011056170, 94538341987655, 94496044033296, 94452446464913, 94410773117873, 94373592346808, 94342472021637, 94317902381692, 94299481943755, 94286297385604]
private lemma lenIn_c_4 : allPos s0In_4 = true ∧ sumCellLen false 320 64 s0In_4 ≤ 29690547082156 := by decide
private lemma lenIn_i_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((80 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29690547082156 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_4 64 80 29690547082156 rfl lenIn_c_4
private def s0In_5 : List Int := [94277382618269, 94272125929061, 94270510928914, 94273122861596, 94280915311894, 94294797793511, 94315155847470, 94341439245910, 94371944193947, 94403873474610, 94433693348359, 94457732428645, 94472902958421, 94477384833501, 94471108278294, 94455905386291]
private lemma lenIn_c_5 : allPos s0In_5 = true ∧ sumCellLen false 320 80 s0In_5 ≤ 29651097037268 := by decide
private lemma lenIn_i_5 : ∫ u in ((2 * (80 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29651097037268 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_5 80 96 29651097037268 rfl lenIn_c_5
private def s0In_6 : List Int := [94435267970737, 94413735446894, 94396022696153, 94386063984488, 94386178662121, 94396548915542, 94415140688263, 94438107494976, 94460612369651, 94477908215160, 94486452468289, 94484813282792, 94474157121731, 94458186910714, 94442511042374, 94433544537884]
private lemma lenIn_c_6 : allPos s0In_6 = true ∧ sumCellLen false 320 96 s0In_6 ≤ 29673776593279 := by decide
private lemma lenIn_i_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((112 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29673776593279 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_6 96 112 29673776593279 rfl lenIn_c_6
private def s0In_7 : List Int := [94437149312897, 94457287314077, 94494971849290, 94547753557535, 94609876262475, 94673104602596, 94728087682152, 94766010101527, 94780217303385, 94767499648452, 94728779883012, 94669060252592, 94596627072975, 94521654611176, 94454468053689, 94403793025932]
private lemma lenIn_c_7 : allPos s0In_7 = true ∧ sumCellLen false 320 112 s0In_7 ≤ 29726339513528 := by decide
private lemma lenIn_i_7 : ∫ u in ((2 * (112 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29726339513528 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_7 112 128 29726339513528 rfl lenIn_c_7
private def s0In_8 : List Int := [94375322219183, 94370867172688, 94388248110797, 94421930862302, 94464276489997, 94507154240977, 94543603017701, 94569222047911, 94583027873288, 94587621214421, 94588643027965, 94593636785786, 94610544834773, 94646127292305, 94704591291824, 94786661488111]
private lemma lenIn_c_8 : allPos s0In_8 = true ∧ sumCellLen false 320 128 s0In_8 ≤ 29708063520810 := by decide
private lemma lenIn_i_8 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((144 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29708063520810 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_8 128 144 29708063520810 rfl lenIn_c_8
private def s0In_9 : List Int := [94889228590495, 95005606975199, 95126337944272, 95240405074310, 95336684914680, 95405436521520, 95439633279016, 95435959746247, 95395336662727, 95322898714690, 95227426390482, 95120312691823, 95014211392834, 94921551834152, 94853109657306, 94816797582683]
private lemma lenIn_c_9 : allPos s0In_9 = true ∧ sumCellLen false 320 144 s0In_9 ≤ 29900318098451 := by decide
private lemma lenIn_i_9 : ∫ u in ((2 * (144 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (29900318098451 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound false (by decide : 0 < 320) s0In_9 144 160 29900318098451 rfl lenIn_c_9
private lemma p_0_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59481180875676 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_0 lenIn_i_1
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59553389158142 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_2 lenIn_i_3
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59341644119424 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_4 lenIn_i_5
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59400116106807 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_6 lenIn_i_7
  convert h using 1; ring
private lemma p_0_8 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (59608381619261 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_8 lenIn_i_9
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (119034570033818 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (118741760226231 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_4 p_0_6
  convert h using 1; ring
private lemma p_2_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (237776330260049 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_0 p_1_2
  convert h using 1; ring
lemma strandLen_in_partA : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (320 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (320 : ℝ)), ‖strandVel false 1 u‖ ≤ (297384711879310 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_2_0 p_0_8
  convert h using 1; ring

end TightKnotC22b
