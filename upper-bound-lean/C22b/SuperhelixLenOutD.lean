module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixLenInB

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_0 : List Int := [508912980449510, 509685276011356, 510510804331293, 511382487101468, 512292867173575, 513234188171790, 514198476643130, 515177625771661, 516163479678954, 517147917340249, 518122935164904, 519080727319417, 520013762911236, 520914859200821, 521777250067377, 522594649018833]
private lemma lenOut_c_0 : allPos s0Out_0 = true ∧ sumCellLen512 true 384 s0Out_0 ≤ 101265941529603 := by decide +kernel
private lemma lenOut_i_0 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((400 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101265941529603 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_0 384 400 101265941529603 rfl (by decide) lenOut_c_0
private def s0Out_1 : List Int := [523361306109299, 524072058205670, 524722372128135, 525308380277808, 525826908455241, 526275495667873, 526652405819037, 526956631267112, 527187888338628, 527346604972439, 527433900763499, 527451559761756, 527401996464595, 527288215517913, 527113765710949, 526882688912337]
private lemma lenOut_c_1 : allPos s0Out_1 = true ∧ sumCellLen512 true 400 s0Out_1 ≤ 103353810739117 := by decide +kernel
private lemma lenOut_i_1 : ∫ u in ((2 * (400 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (103353810739117 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_1 400 416 103353810739117 rfl (by decide) lenOut_c_1
private def s0Out_2 : List Int := [526599464648046, 526268951066233, 525896323067487, 525487008402240, 525046622548739, 524580903185531, 524095645061578, 523596636044960, 523089595098125, 522580112884868, 522073595661749, 521575213045873, 521089850183721, 520622064771923, 520176049303157, 519755598829952]
private lemma lenOut_c_2 : allPos s0Out_2 = true ∧ sumCellLen512 true 416 s0Out_2 ≤ 102756286860267 := by decide +kernel
private lemma lenOut_i_2 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((432 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102756286860267 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_2 416 432 102756286860267 rfl (by decide) lenOut_c_2
private def s0Out_3 : List Int := [519364084457304, 519004432692782, 518679110703417, 518390117450147, 518138980597849, 517926759029562, 517754050730654, 517621005751265, 517527343904909, 517472376816891, 517455033899386, 517473891798883, 517527206838255, 517612949957580, 517728843646389, 517872400354026]
private lemma lenOut_c_3 : allPos s0Out_3 = true ∧ sumCellLen512 true 432 s0Out_3 ≤ 101713659200522 := by decide +kernel
private lemma lenOut_i_3 : ∫ u in ((2 * (432 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101713659200522 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_3 432 448 101713659200522 rfl (by decide) lenOut_c_3
private def s0Out_4 : List Int := [518040961864526, 518231739127431, 518441852045714, 518668368737452, 518908343806957, 519158855185595, 519417039130903, 519680123005457, 519945455493032, 520210533950221, 520473028634830, 520730803598069, 520981934076511, 521224720269622, 521457697439044, 521679642318664]
private lemma lenOut_c_4 : allPos s0Out_4 = true ∧ sumCellLen512 true 448 s0Out_4 ≤ 102078310588450 := by decide +kernel
private lemma lenOut_i_4 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((464 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102078310588450 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_4 448 464 102078310588450 rfl (by decide) lenOut_c_4
private def s0Out_5 : List Int := [521889575873589, 522086762497575, 522270705785171, 522441141060390, 522598024885116, 522741521808260, 522871988649162, 522989956636514, 523096111746215, 523191273597443, 523276373276893, 523352430464519, 523420530233147, 523481799886184, 523537386184919, 523588433299316]
private lemma lenOut_c_5 : allPos s0Out_5 = true ∧ sumCellLen512 true 464 s0Out_5 ≤ 102686636845477 := by decide +kernel
private lemma lenOut_i_5 : ∫ u in ((2 * (464 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102686636845477 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_5 464 480 102686636845477 rfl (by decide) lenOut_c_5
private def s0Out_6 : List Int := [523636061793163, 523681348928979, 523725310547826, 523768884747231, 523812917546097, 523858150689330, 523905211708840, 523954606320209, 524006713197646, 524061781133966, 524119928557517, 524181145343862, 524245296829191, 524312129901929, 524381281022322, 524452285994417]
private lemma lenOut_c_6 : allPos s0Out_6 = true ∧ sumCellLen512 true 480 s0Out_6 ≤ 102898108204065 := by decide +kernel
private lemma lenOut_i_6 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((496 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102898108204065 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_6 480 496 102898108204065 rfl (by decide) lenOut_c_6
private def s0Out_7 : List Int := [524524591293112, 524597566729292, 524670519220463, 524742707420718, 524813356954930, 524881675995281, 524946870916628, 525008161767582, 525064797299751, 525116069305737, 525161326029319, 525199984426617, 525231541076531, 525255581561356, 525271788162909, 525279945748324]
private lemma lenOut_c_7 : allPos s0Out_7 = true ∧ sumCellLen512 true 496 s0Out_7 ≤ 103089596697121 := by decide +kernel
private lemma lenOut_i_7 : ∫ u in ((2 * (496 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (103089596697121 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_7 496 512 103089596697121 rfl (by decide) lenOut_c_7
private lemma p_0_0 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (204619752268720 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_0 lenOut_i_1
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (204469946060789 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_2 lenOut_i_3
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (204764947433927 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_4 lenOut_i_5
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (205987704901186 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_6 lenOut_i_7
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (409089698329509 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (410752652335113 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partD : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (819842350664622 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
