module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixLenOutA

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_0 : List Int := [508200540993335, 507554054329293, 506979024084228, 506480300555986, 506062027332648, 505727595479610, 505479605883508, 505319840241858, 505249241079543, 505267901059222, 505375061734104, 505569121771172, 505847654551898, 506207434938622, 506644474879455, 507154067415208]
private lemma lenOut_c_0 : allPos s0Out_0 = true ∧ sumCellLen512 true 128 s0Out_0 ≤ 99399579279621 := by decide +kernel
private lemma lenOut_i_0 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((144 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (99399579279621 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_0 128 144 99399579279621 rfl (by decide) lenOut_c_0
private def s0Out_1 : List Int := [507730838549327, 508368806348332, 509061446556025, 509801763931427, 510582368458389, 511395555523412, 512233389119866, 513087787109016, 513950607552340, 514813735125223, 515669166628455, 516509094630587, 517325988302086, 518112670538593, 518862390517584, 519568890887984]
private lemma lenOut_c_1 : allPos s0Out_1 = true ∧ sumCellLen512 true 144 s0Out_1 ≤ 100847392093796 := by decide +kernel
private lemma lenOut_i_1 : ∫ u in ((2 * (144 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (100847392093796 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_1 144 160 100847392093796 rfl (by decide) lenOut_c_1
private def s0Out_2 : List Int := [520226468856687, 520830030507601, 521375137769093, 521858047531901, 522275742512796, 522625953556955, 522907173175354, 523118660219109, 523260435701386, 523333269886619, 523338660875848, 523278805023784, 523156559626250, 522975398415152, 522739360488423, 522452993385220]
private lemma lenOut_c_2 : allPos s0Out_2 = true ∧ sumCellLen512 true 160 s0Out_2 ≤ 102598939860104 := by decide +kernel
private lemma lenOut_i_2 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((176 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102598939860104 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_2 160 176 102598939860104 rfl (by decide) lenOut_c_2
private def s0Out_3 : List Int := [522121291088582, 521749627797727, 521343688359670, 520909396282735, 520452840272437, 519980200233032, 519497673665454, 519011403363957, 518527407272902, 518051511308620, 517589285886804, 517145986818439, 516726501155818, 516335298482089, 515976388048004, 515653282070421]
private lemma lenOut_c_3 : allPos s0Out_3 = true ∧ sumCellLen512 true 176 s0Out_3 ≤ 101879247367622 := by decide +kernel
private lemma lenOut_i_3 : ∫ u in ((2 * (176 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101879247367622 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_3 176 192 101879247367622 rfl (by decide) lenOut_c_3
private def s0Out_4 : List Int := [515368965419452, 515125871838620, 514925866765572, 514770236750482, 514659685407337, 514594335778265, 514573738943449, 514596888668194, 514662241842208, 514767744434390, 514910862656199, 515088618997183, 515297632767279, 515534164748323, 515794165524656, 516073327025904]
private lemma lenOut_c_4 : allPos s0Out_4 = true ∧ sumCellLen512 true 192 s0Out_4 ≤ 101138982337327 := by decide +kernel
private lemma lenOut_i_4 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((208 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101138982337327 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_4 192 208 101138982337327 rfl (by decide) lenOut_c_4
private def s0Out_5 : List Int := [516367136777485, 516670934314194, 516979969171996, 517289459833767, 517594652968516, 517890882270796, 518173626183301, 518438563767967, 518681627986474, 518899055657448, 519087433378790, 519243738739368, 519365376195547, 519450207055226, 519496573093793, 519503313423327]
private lemma lenOut_c_5 : allPos s0Out_5 = true ∧ sumCellLen512 true 208 s0Out_5 ≤ 101781824781692 := by decide +kernel
private lemma lenOut_i_5 : ∫ u in ((2 * (208 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101781824781692 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_5 208 224 101781824781692 rfl (by decide) lenOut_c_5
private def s0Out_6 : List Int := [519469774344818, 519395812033961, 519281788038126, 519128557696588, 518937451730933, 518710251386701, 518449157636028, 518156755069716, 517835971213887, 517490032095085, 517122414946611, 516736798995121, 516337015286440, 515926996503751, 515510727697411, 515092198785626]
private lemma lenOut_c_6 : allPos s0Out_6 = true ∧ sumCellLen512 true 224 s0Out_6 ≤ 101664191484447 := by decide +kernel
private lemma lenOut_i_6 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((240 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101664191484447 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_6 224 240 101664191484447 rfl (by decide) lenOut_c_6
private def s0Out_7 : List Int := [514675359599407, 514264078137279, 513862102568590, 513473027382545, 513100263930655, 512747015457243, 512416256562630, 512110716904098, 511832868814373, 511584918413420, 511368799710253, 511186171140649, 511038413965913, 510926631968568, 510851651920704, 510814024368538]
private lemma lenOut_c_7 : allPos s0Out_7 = true ∧ sumCellLen512 true 240 s0Out_7 ≤ 100591402014035 := by decide +kernel
private lemma lenOut_i_7 : ∫ u in ((2 * (240 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (100591402014035 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_7 240 256 100591402014035 rfl (by decide) lenOut_c_7
private lemma p_0_0 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (200246971373417 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_0 lenOut_i_1
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (204478187227726 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_2 lenOut_i_3
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (202920807119019 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_4 lenOut_i_5
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (202255593498482 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_6 lenOut_i_7
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (404725158601143 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (405176400617501 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partB : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (809901559218644 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
