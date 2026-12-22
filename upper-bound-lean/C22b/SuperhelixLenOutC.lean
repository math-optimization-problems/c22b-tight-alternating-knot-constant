module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixLenOutD

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_0 : List Int := [510814024368538, 510851651920704, 510926631968568, 511038413965913, 511186171140649, 511368799710253, 511584918413420, 511832868814373, 512110716904098, 512416256562630, 512747015457243, 513100263930655, 513473027382545, 513862102568590, 514264078137279, 514675359599407]
private lemma lenOut_c_0 : allPos s0Out_0 = true ∧ sumCellLen512 true 256 s0Out_0 ≤ 100591402014035 := by decide +kernel
private lemma lenOut_i_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((272 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (100591402014035 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_0 256 272 100591402014035 rfl (by decide) lenOut_c_0
private def s0Out_1 : List Int := [515092198785626, 515510727697411, 515926996503751, 516337015286440, 516736798995121, 517122414946611, 517490032095085, 517835971213887, 518156755069716, 518449157636028, 518710251386701, 518937451730933, 519128557696588, 519281788038126, 519395812033961, 519469774344818]
private lemma lenOut_c_1 : allPos s0Out_1 = true ∧ sumCellLen512 true 272 s0Out_1 ≤ 101664191484447 := by decide +kernel
private lemma lenOut_i_1 : ∫ u in ((2 * (272 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101664191484447 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_1 272 288 101664191484447 rfl (by decide) lenOut_c_1
private def s0Out_2 : List Int := [519503313423327, 519496573093793, 519450207055226, 519365376195547, 519243738739368, 519087433378790, 518899055657448, 518681627986474, 518438563767967, 518173626183301, 517890882270796, 517594652968516, 517289459833767, 516979969171996, 516670934314194, 516367136777485]
private lemma lenOut_c_2 : allPos s0Out_2 = true ∧ sumCellLen512 true 288 s0Out_2 ≤ 101781824781692 := by decide +kernel
private lemma lenOut_i_2 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((304 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101781824781692 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_2 288 304 101781824781692 rfl (by decide) lenOut_c_2
private def s0Out_3 : List Int := [516073327025904, 515794165524656, 515534164748323, 515297632767279, 515088618997183, 514910862656199, 514767744434390, 514662241842208, 514596888668194, 514573738943449, 514594335778265, 514659685407337, 514770236750482, 514925866765572, 515125871838620, 515368965419452]
private lemma lenOut_c_3 : allPos s0Out_3 = true ∧ sumCellLen512 true 304 s0Out_3 ≤ 101138982337327 := by decide +kernel
private lemma lenOut_i_3 : ∫ u in ((2 * (304 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101138982337327 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_3 304 320 101138982337327 rfl (by decide) lenOut_c_3
private def s0Out_4 : List Int := [515653282070421, 515976388048004, 516335298482089, 516726501155818, 517145986818439, 517589285886804, 518051511308620, 518527407272902, 519011403363957, 519497673665454, 519980200233032, 520452840272437, 520909396282735, 521343688359670, 521749627797727, 522121291088582]
private lemma lenOut_c_4 : allPos s0Out_4 = true ∧ sumCellLen512 true 320 s0Out_4 ≤ 101879247367622 := by decide +kernel
private lemma lenOut_i_4 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((336 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101879247367622 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_4 320 336 101879247367622 rfl (by decide) lenOut_c_4
private def s0Out_5 : List Int := [522452993385220, 522739360488423, 522975398415152, 523156559626250, 523278805023784, 523338660875848, 523333269886619, 523260435701386, 523118660219109, 522907173175354, 522625953556955, 522275742512796, 521858047531901, 521375137769093, 520830030507601, 520226468856687]
private lemma lenOut_c_5 : allPos s0Out_5 = true ∧ sumCellLen512 true 336 s0Out_5 ≤ 102598939860104 := by decide +kernel
private lemma lenOut_i_5 : ∫ u in ((2 * (336 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102598939860104 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_5 336 352 102598939860104 rfl (by decide) lenOut_c_5
private def s0Out_6 : List Int := [519568890887984, 518862390517584, 518112670538593, 517325988302086, 516509094630587, 515669166628455, 514813735125223, 513950607552340, 513087787109016, 512233389119866, 511395555523412, 510582368458389, 509801763931427, 509061446556025, 508368806348332, 507730838549327]
private lemma lenOut_c_6 : allPos s0Out_6 = true ∧ sumCellLen512 true 352 s0Out_6 ≤ 100847392093796 := by decide +kernel
private lemma lenOut_i_6 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((368 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (100847392093796 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_6 352 368 100847392093796 rfl (by decide) lenOut_c_6
private def s0Out_7 : List Int := [507154067415208, 506644474879455, 506207434938622, 505847654551898, 505569121771172, 505375061734104, 505267901059222, 505249241079543, 505319840241858, 505479605883508, 505727595479610, 506062027332648, 506480300555986, 506979024084228, 507554054329293, 508200540993335]
private lemma lenOut_c_7 : allPos s0Out_7 = true ∧ sumCellLen512 true 368 s0Out_7 ≤ 99399579279621 := by decide +kernel
private lemma lenOut_i_7 : ∫ u in ((2 * (368 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (99399579279621 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_7 368 384 99399579279621 rfl (by decide) lenOut_c_7
private lemma p_0_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (202255593498482 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_0 lenOut_i_1
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (202920807119019 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_2 lenOut_i_3
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (204478187227726 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_4 lenOut_i_5
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (200246971373417 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_6 lenOut_i_7
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (405176400617501 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (404725158601143 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partC : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (809901559218644 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
