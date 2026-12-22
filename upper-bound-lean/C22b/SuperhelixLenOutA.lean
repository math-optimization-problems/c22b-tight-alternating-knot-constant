module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixLenInA

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0Out_0 : List Int := [525279945748324, 525271788162909, 525255581561356, 525231541076531, 525199984426617, 525161326029319, 525116069305737, 525064797299751, 525008161767582, 524946870916628, 524881675995281, 524813356954930, 524742707420718, 524670519220463, 524597566729292, 524524591293112]
private lemma lenOut_c_0 : allPos s0Out_0 = true ∧ sumCellLen512 true 0 s0Out_0 ≤ 103089596697121 := by decide +kernel
private lemma lenOut_i_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((16 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (103089596697121 : ℝ) / scaleR := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat] using
    int_norm_strandVel_chunk_le_of_bound_512 true s0Out_0 0 16 103089596697121 rfl (by decide) lenOut_c_0
private def s0Out_1 : List Int := [524452285994417, 524381281022322, 524312129901929, 524245296829191, 524181145343862, 524119928557517, 524061781133966, 524006713197646, 523954606320209, 523905211708840, 523858150689330, 523812917546097, 523768884747231, 523725310547826, 523681348928979, 523636061793163]
private lemma lenOut_c_1 : allPos s0Out_1 = true ∧ sumCellLen512 true 16 s0Out_1 ≤ 102898108204065 := by decide +kernel
private lemma lenOut_i_1 : ∫ u in ((2 * (16 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102898108204065 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_1 16 32 102898108204065 rfl (by decide) lenOut_c_1
private def s0Out_2 : List Int := [523588433299316, 523537386184919, 523481799886184, 523420530233147, 523352430464519, 523276373276893, 523191273597443, 523096111746215, 522989956636514, 522871988649162, 522741521808260, 522598024885116, 522441141060390, 522270705785171, 522086762497575, 521889575873589]
private lemma lenOut_c_2 : allPos s0Out_2 = true ∧ sumCellLen512 true 32 s0Out_2 ≤ 102686636845477 := by decide +kernel
private lemma lenOut_i_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((48 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102686636845477 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_2 32 48 102686636845477 rfl (by decide) lenOut_c_2
private def s0Out_3 : List Int := [521679642318664, 521457697439044, 521224720269622, 520981934076511, 520730803598069, 520473028634830, 520210533950221, 519945455493032, 519680123005457, 519417039130903, 519158855185595, 518908343806957, 518668368737452, 518441852045714, 518231739127431, 518040961864526]
private lemma lenOut_c_3 : allPos s0Out_3 = true ∧ sumCellLen512 true 48 s0Out_3 ≤ 102078310588450 := by decide +kernel
private lemma lenOut_i_3 : ∫ u in ((2 * (48 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102078310588450 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_3 48 64 102078310588450 rfl (by decide) lenOut_c_3
private def s0Out_4 : List Int := [517872400354026, 517728843646389, 517612949957580, 517527206838255, 517473891798883, 517455033899386, 517472376816891, 517527343904909, 517621005751265, 517754050730654, 517926759029562, 518138980597849, 518390117450147, 518679110703417, 519004432692782, 519364084457304]
private lemma lenOut_c_4 : allPos s0Out_4 = true ∧ sumCellLen512 true 64 s0Out_4 ≤ 101713659200522 := by decide +kernel
private lemma lenOut_i_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((80 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101713659200522 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_4 64 80 101713659200522 rfl (by decide) lenOut_c_4
private def s0Out_5 : List Int := [519755598829952, 520176049303157, 520622064771923, 521089850183721, 521575213045873, 522073595661749, 522580112884868, 523089595098125, 523596636044960, 524095645061578, 524580903185531, 525046622548739, 525487008402240, 525896323067487, 526268951066233, 526599464648046]
private lemma lenOut_c_5 : allPos s0Out_5 = true ∧ sumCellLen512 true 80 s0Out_5 ≤ 102756286860267 := by decide +kernel
private lemma lenOut_i_5 : ∫ u in ((2 * (80 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (102756286860267 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_5 80 96 102756286860267 rfl (by decide) lenOut_c_5
private def s0Out_6 : List Int := [526882688912337, 527113765710949, 527288215517913, 527401996464595, 527451559761756, 527433900763499, 527346604972439, 527187888338628, 526956631267112, 526652405819037, 526275495667873, 525826908455241, 525308380277808, 524722372128135, 524072058205670, 523361306109299]
private lemma lenOut_c_6 : allPos s0Out_6 = true ∧ sumCellLen512 true 96 s0Out_6 ≤ 103353810739117 := by decide +kernel
private lemma lenOut_i_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((112 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (103353810739117 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_6 96 112 103353810739117 rfl (by decide) lenOut_c_6
private def s0Out_7 : List Int := [522594649018833, 521777250067377, 520914859200821, 520013762911236, 519080727319417, 518122935164904, 517147917340249, 516163479678954, 515177625771661, 514198476643130, 513234188171790, 512292867173575, 511382487101468, 510510804331293, 509685276011356, 508912980449510]
private lemma lenOut_c_7 : allPos s0Out_7 = true ∧ sumCellLen512 true 112 s0Out_7 ≤ 101265941529603 := by decide +kernel
private lemma lenOut_i_7 : ∫ u in ((2 * (112 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (101265941529603 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 true s0Out_7 112 128 101265941529603 rfl (by decide) lenOut_c_7
private lemma p_0_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (205987704901186 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_0 lenOut_i_1
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (204764947433927 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_2 lenOut_i_3
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (204469946060789 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_4 lenOut_i_5
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (204619752268720 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) lenOut_i_6 lenOut_i_7
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (410752652335113 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_0 p_0_2
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (409089698329509 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_0_4 p_0_6
  convert h using 1; ring
lemma strandLen_out_partA : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel true 1 u‖ ≤ (819842350664622 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel true 1) p_1_0 p_1_2
  convert h using 1; ring

end TightKnotC22b
