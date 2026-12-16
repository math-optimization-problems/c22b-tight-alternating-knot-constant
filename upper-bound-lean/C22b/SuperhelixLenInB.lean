module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixDistMainB3

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0In_16 : List Int := [94813973204074, 94828369226590, 94856510733797, 94897123993509, 94948366010080, 95007903455887, 95073014057373, 95140706810370, 95207856261685, 95271345010107, 95328207700195, 95375769243768, 95411769934441, 95434470568469, 95442731663864, 95436062291661]
private lemma lenIn_c_16 : allPos s0In_16 = true ∧ sumCellLen512 false 256 s0In_16 ≤ 18684815228039 := by decide +kernel
private lemma lenIn_i_16 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((272 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18684815228039 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_16 256 272 18684815228039 rfl (by decide) lenIn_c_16
private def s0In_17 : List Int := [95414635788843, 95379271545713, 95331383992762, 95272901706040, 95206161096924, 95133780386075, 95058520466104, 94983139841344, 94910251128712, 94842186628550, 94780880235316, 94727772426753, 94683744199798, 94649084561051, 94623494496506, 94606128259497]
private lemma lenIn_c_17 : allPos s0In_17 = true ∧ sumCellLen512 false 272 s0In_17 ≤ 18649627362187 := by decide +kernel
private lemma lenIn_i_17 : ∫ u in ((2 * (272 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18649627362187 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_17 272 288 18649627362187 rfl (by decide) lenIn_c_17
private def s0In_18 : List Int := [94595670406497, 94590444440264, 94588546404672, 94587994573985, 94586884743117, 94583539766475, 94576642046832, 94565338684364, 94549310893627, 94528801931880, 94504600931035, 94477983418191, 94450612670333, 94424409103857, 94401397413834, 94383542964789]
private lemma lenIn_c_18 : allPos s0In_18 = true ∧ sumCellLen512 false 288 s0In_18 ≤ 18561227989348 := by decide +kernel
private lemma lenIn_i_18 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((304 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18561227989348 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_18 288 304 18561227989348 rfl (by decide) lenIn_c_18
private def s0In_19 : List Int := [94372589857240, 94369913083602, 94376396235831, 94392344397660, 94417439263300, 94450740368198, 94490732816045, 94535418321578, 94582443037049, 94629252767117, 94673264040446, 94712038271954, 94743446017798, 94765809115421, 94778010235781, 94779561915768]
private lemma lenIn_c_19 : allPos s0In_19 = true ∧ sumCellLen512 false 304 s0In_19 ≤ 18569513162777 := by decide +kernel
private lemma lenIn_i_19 : ∫ u in ((2 * (304 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18569513162777 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_19 304 320 18569513162777 rfl (by decide) lenIn_c_19
private def s0In_20 : List Int := [94770630269063, 94752012051575, 94725067299290, 94691613100440, 94653786947031, 94613890322059, 94574224546372, 94536931336547, 94503849974817, 94476401515001, 94455508160117, 94441553041300, 94434382336724, 94433348280836, 94437388398159, 94445133532713]
private lemma lenIn_c_20 : allPos s0In_20 = true ∧ sumCellLen512 false 320 s0In_20 ≤ 18567996777817 := by decide +kernel
private lemma lenIn_i_20 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((336 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18567996777817 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_20 320 336 18567996777817 rfl (by decide) lenIn_c_20
private def s0In_21 : List Int := [94455035144333, 94465501079287, 94475028668780, 94482324577944, 94486402234873, 94486649782350, 94482864110037, 94475249418270, 94464381695191, 94451143215359, 94436633482949, 94422064766711, 94408651389587, 94397502170453, 94389524877292, 94385350295271]
private lemma lenIn_c_21 : allPos s0In_21 = true ∧ sumCellLen512 false 336 s0In_21 ≤ 18546116222890 := by decide +kernel
private lemma lenIn_i_21 : ∫ u in ((2 * (336 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18546116222890 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_21 336 352 18546116222890 rfl (by decide) lenIn_c_21
private def s0In_22 : List Int := [94385281658471, 94389272913399, 94396936767893, 94407580954519, 94420268814989, 94433898386191, 94447292795678, 94459294058091, 94468852351461, 94475103518656, 94477428814729, 94475492665684, 94469256257100, 94458966937887, 94445125511028, 94428435307978]
private lemma lenIn_c_22 : allPos s0In_22 = true ∧ sumCellLen512 false 352 s0In_22 ≤ 18544547243412 := by decide +kernel
private lemma lenIn_i_22 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((368 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18544547243412 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_22 352 368 18544547243412 rfl (by decide) lenIn_c_22
private def s0In_23 : List Int := [94409738351841, 94389944800286, 94369962154980, 94350630431890, 94332668645067, 94316636665014, 94302914900435, 94291702472828, 94283032776198, 94276803701479, 94272818497167, 94270832353386, 94270599406837, 94271914999029, 94274648658203, 94278764349443]
private lemma lenIn_c_23 : allPos s0In_23 = true ∧ sumCellLen512 false 368 s0In_23 ≤ 18519050313789 := by decide +kernel
private lemma lenIn_i_23 : ∫ u in ((2 * (368 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18519050313789 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_23 368 384 18519050313789 rfl (by decide) lenIn_c_23
private def s0In_24 : List Int := [94284325942300, 94291487438110, 94300469127607, 94311522350192, 94324886757997, 94340744822826, 94359178689511, 94380134332004, 94403397325069, 94428583466597, 94455146069891, 94482400128289, 94509561885267, 94535800777670, 94560299409523, 94582316282757]
private lemma lenIn_c_24 : allPos s0In_24 = true ∧ sumCellLen512 false 384 s0In_24 ≤ 18538486164194 := by decide +kernel
private lemma lenIn_i_24 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((400 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18538486164194 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_24 384 400 18538486164194 rfl (by decide) lenIn_c_24
private def s0In_25 : List Int := [94601245555914, 94616668175733, 94628389335000, 94636458306886, 94641168205801, 94643034988557, 94642756886047, 94641157265377, 94639115498929, 94637491610186, 94637051163247, 94638396993597, 94641913928405, 94647731649387, 94655709394080, 94665444389150]
private lemma lenIn_c_25 : allPos s0In_25 = true ∧ sumCellLen512 false 400 s0In_25 ≤ 18583400942722 := by decide +kernel
private lemma lenIn_i_25 : ∫ u in ((2 * (400 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18583400942722 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_25 400 416 18583400942722 rfl (by decide) lenIn_c_25
private def s0In_26 : List Int := [94676303917039, 94687478888015, 94698054896825, 94707095140471, 94713728400439, 94717234659138, 94717120897625, 94713180233980, 94705528779756, 94694616336957, 94681209187459, 94666345574603, 94651266827343, 94637329229104, 94625903477688, 94618269763013]
private lemma lenIn_c_26 : allPos s0In_26 = true ∧ sumCellLen512 false 416 s0In_26 ≤ 18591909217832 := by decide +kernel
private lemma lenIn_i_26 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((432 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18591909217832 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_26 416 432 18591909217832 rfl (by decide) lenIn_c_26
private def s0In_27 : List Int := [94615516989714, 94618454442885, 94627543261072, 94642853517410, 94664050660921, 94690412702011, 94720877044886, 94754113466928, 94788617619690, 94822817745620, 94855186200195, 94884346941981, 94909170438425, 94928848425357, 94942942582759, 94951403319667]
private lemma lenIn_c_27 : allPos s0In_27 = true ∧ sumCellLen512 false 432 s0In_27 ≤ 18610352966686 := by decide +kernel
private lemma lenIn_i_27 : ∫ u in ((2 * (432 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18610352966686 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_27 432 448 18610352966686 rfl (by decide) lenIn_c_27
private def s0In_28 : List Int := [94954557330892, 94953065184700, 94947852706745, 94940022123021, 94930750619927, 94921185032944, 94912341690411, 94905019994097, 94899737150217, 94896689670643, 94895744984884, 94896463928038, 94898152195815, 94899936309269, 94900857421801, 94899974621918]
private lemma lenIn_c_28 : allPos s0In_28 = true ∧ sumCellLen512 false 448 s0In_28 ≤ 18637736426613 := by decide +kernel
private lemma lenIn_i_28 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((464 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18637736426613 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_28 448 464 18637736426613 rfl (by decide) lenIn_c_28
private def s0In_29 : List Int := [94896468404292, 94889734797854, 94879461302851, 94865677251163, 94848773358623, 94829487887875, 94808859752760, 94788151795128, 94768750097327, 94752047322042, 94739319530373, 94731606614223, 94729606362482, 94733591295825, 94743355833632, 94758199212084]
private lemma lenIn_c_29 : allPos s0In_29 = true ∧ sumCellLen512 false 464 s0In_29 ≤ 18614503751932 := by decide +kernel
private lemma lenIn_i_29 : ∫ u in ((2 * (464 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18614503751932 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_29 464 480 18614503751932 rfl (by decide) lenIn_c_29
private def s0In_30 : List Int := [94776946990650, 94798011115218, 94819485520424, 94839271349658, 94855223257018, 94865306172017, 94867750570872, 94861193898552, 94844796438888, 94818321645051, 94782173617590, 94737387824674, 94685574977810, 94628821831272, 94569556176751, 94510386128884]
private lemma lenIn_c_30 : allPos s0In_30 = true ∧ sumCellLen512 false 480 s0In_30 ≤ 18608303142822 := by decide +kernel
private lemma lenIn_i_30 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((496 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18608303142822 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_30 480 496 18608303142822 rfl (by decide) lenIn_c_30
private def s0In_31 : List Int := [94453925698843, 94402619513660, 94358579365182, 94323444173236, 94298273098754, 94283479143885, 94278807816921, 94283362469736, 94295674862261, 94313816483747, 94335543290069, 94358463969717, 94380219828224, 94398663109202, 94412020259880, 94419027432618]
private lemma lenIn_c_31 : allPos s0In_31 = true ∧ sumCellLen512 false 496 s0In_31 ≤ 18526502303503 := by decide +kernel
private lemma lenIn_i_31 : ∫ u in ((2 * (496 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18526502303503 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_31 496 512 18526502303503 rfl (by decide) lenIn_c_31
private lemma p_0_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((288 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37334442590226 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_16 lenIn_i_17
  convert h using 1; ring
private lemma p_0_1 : ∫ u in ((2 * (288 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37130741152125 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_18 lenIn_i_19
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((352 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37114113000707 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_20 lenIn_i_21
  convert h using 1; ring
private lemma p_0_3 : ∫ u in ((2 * (352 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37063597557201 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_22 lenIn_i_23
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((416 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37121887106916 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_24 lenIn_i_25
  convert h using 1; ring
private lemma p_0_5 : ∫ u in ((2 * (416 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37202262184518 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_26 lenIn_i_27
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((480 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37252240178545 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_28 lenIn_i_29
  convert h using 1; ring
private lemma p_0_7 : ∫ u in ((2 * (480 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37134805446325 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_30 lenIn_i_31
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((320 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (74465183742351 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_0 p_0_1
  convert h using 1; ring
private lemma p_1_1 : ∫ u in ((2 * (320 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (74177710557908 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_2 p_0_3
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((448 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (74324149291434 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_4 p_0_5
  convert h using 1; ring
private lemma p_1_3 : ∫ u in ((2 * (448 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (74387045624870 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_6 p_0_7
  convert h using 1; ring
private lemma p_2_0 : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((384 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (148642894300259 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_0 p_1_1
  convert h using 1; ring
private lemma p_2_1 : ∫ u in ((2 * (384 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (148711194916304 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_2 p_1_3
  convert h using 1; ring
lemma strandLen_in_partB : ∫ u in ((2 * (256 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (297354089216563 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_2_0 p_2_1
  convert h using 1; ring

end TightKnotC22b
