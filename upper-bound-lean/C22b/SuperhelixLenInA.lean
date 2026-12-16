module

public import C22b.SuperhelixLenBase
import C22b.SuperhelixDistOI2B2

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

private def s0In_0 : List Int := [94419027432618, 94412020259880, 94398663109202, 94380219828224, 94358463969717, 94335543290069, 94313816483747, 94295674862261, 94283362469736, 94278807816921, 94283479143885, 94298273098754, 94323444173236, 94358579365182, 94402619513660, 94453925698843]
private lemma lenIn_c_0 : allPos s0In_0 = true ∧ sumCellLen512 false 0 s0In_0 ≤ 18526502303503 := by decide +kernel
private lemma lenIn_i_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((16 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18526502303503 : ℝ) / scaleR := by
  simpa only [Nat.cast_zero, Nat.cast_ofNat, Int.cast_ofNat] using
    int_norm_strandVel_chunk_le_of_bound_512 false s0In_0 0 16 18526502303503 rfl (by decide) lenIn_c_0
private def s0In_1 : List Int := [94510386128884, 94569556176751, 94628821831272, 94685574977810, 94737387824674, 94782173617590, 94818321645051, 94844796438888, 94861193898552, 94867750570872, 94865306172017, 94855223257018, 94839271349658, 94819485520424, 94798011115218, 94776946990650]
private lemma lenIn_c_1 : allPos s0In_1 = true ∧ sumCellLen512 false 16 s0In_1 ≤ 18608303142822 := by decide +kernel
private lemma lenIn_i_1 : ∫ u in ((2 * (16 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18608303142822 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_1 16 32 18608303142822 rfl (by decide) lenIn_c_1
private def s0In_2 : List Int := [94758199212084, 94743355833632, 94733591295825, 94729606362482, 94731606614223, 94739319530373, 94752047322042, 94768750097327, 94788151795128, 94808859752760, 94829487887875, 94848773358623, 94865677251163, 94879461302851, 94889734797854, 94896468404292]
private lemma lenIn_c_2 : allPos s0In_2 = true ∧ sumCellLen512 false 32 s0In_2 ≤ 18614503751932 := by decide +kernel
private lemma lenIn_i_2 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((48 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18614503751932 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_2 32 48 18614503751932 rfl (by decide) lenIn_c_2
private def s0In_3 : List Int := [94899974621918, 94900857421801, 94899936309269, 94898152195815, 94896463928038, 94895744984884, 94896689670643, 94899737150217, 94905019994097, 94912341690411, 94921185032944, 94930750619927, 94940022123021, 94947852706745, 94953065184700, 94954557330892]
private lemma lenIn_c_3 : allPos s0In_3 = true ∧ sumCellLen512 false 48 s0In_3 ≤ 18637736426613 := by decide +kernel
private lemma lenIn_i_3 : ∫ u in ((2 * (48 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18637736426613 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_3 48 64 18637736426613 rfl (by decide) lenIn_c_3
private def s0In_4 : List Int := [94951403319667, 94942942582759, 94928848425357, 94909170438425, 94884346941981, 94855186200195, 94822817745620, 94788617619690, 94754113466928, 94720877044886, 94690412702011, 94664050660921, 94642853517410, 94627543261072, 94618454442885, 94615516989714]
private lemma lenIn_c_4 : allPos s0In_4 = true ∧ sumCellLen512 false 64 s0In_4 ≤ 18610352966686 := by decide +kernel
private lemma lenIn_i_4 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((80 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18610352966686 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_4 64 80 18610352966686 rfl (by decide) lenIn_c_4
private def s0In_5 : List Int := [94618269763013, 94625903477688, 94637329229104, 94651266827343, 94666345574603, 94681209187459, 94694616336957, 94705528779756, 94713180233980, 94717120897625, 94717234659138, 94713728400439, 94707095140471, 94698054896825, 94687478888015, 94676303917039]
private lemma lenIn_c_5 : allPos s0In_5 = true ∧ sumCellLen512 false 80 s0In_5 ≤ 18591909217832 := by decide +kernel
private lemma lenIn_i_5 : ∫ u in ((2 * (80 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18591909217832 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_5 80 96 18591909217832 rfl (by decide) lenIn_c_5
private def s0In_6 : List Int := [94665444389150, 94655709394080, 94647731649387, 94641913928405, 94638396993597, 94637051163247, 94637491610186, 94639115498929, 94641157265377, 94642756886047, 94643034988557, 94641168205801, 94636458306886, 94628389335000, 94616668175733, 94601245555914]
private lemma lenIn_c_6 : allPos s0In_6 = true ∧ sumCellLen512 false 96 s0In_6 ≤ 18583400942722 := by decide +kernel
private lemma lenIn_i_6 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((112 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18583400942722 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_6 96 112 18583400942722 rfl (by decide) lenIn_c_6
private def s0In_7 : List Int := [94582316282757, 94560299409523, 94535800777670, 94509561885267, 94482400128289, 94455146069891, 94428583466597, 94403397325069, 94380134332004, 94359178689511, 94340744822826, 94324886757997, 94311522350192, 94300469127607, 94291487438110, 94284325942300]
private lemma lenIn_c_7 : allPos s0In_7 = true ∧ sumCellLen512 false 112 s0In_7 ≤ 18538486164194 := by decide +kernel
private lemma lenIn_i_7 : ∫ u in ((2 * (112 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18538486164194 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_7 112 128 18538486164194 rfl (by decide) lenIn_c_7
private def s0In_8 : List Int := [94278764349443, 94274648658203, 94271914999029, 94270599406837, 94270832353386, 94272818497167, 94276803701479, 94283032776198, 94291702472828, 94302914900435, 94316636665014, 94332668645067, 94350630431890, 94369962154980, 94389944800286, 94409738351841]
private lemma lenIn_c_8 : allPos s0In_8 = true ∧ sumCellLen512 false 128 s0In_8 ≤ 18519050313789 := by decide +kernel
private lemma lenIn_i_8 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((144 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18519050313789 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_8 128 144 18519050313789 rfl (by decide) lenIn_c_8
private def s0In_9 : List Int := [94428435307978, 94445125511028, 94458966937887, 94469256257100, 94475492665684, 94477428814729, 94475103518656, 94468852351461, 94459294058091, 94447292795678, 94433898386191, 94420268814989, 94407580954519, 94396936767893, 94389272913399, 94385281658471]
private lemma lenIn_c_9 : allPos s0In_9 = true ∧ sumCellLen512 false 144 s0In_9 ≤ 18544547243412 := by decide +kernel
private lemma lenIn_i_9 : ∫ u in ((2 * (144 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18544547243412 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_9 144 160 18544547243412 rfl (by decide) lenIn_c_9
private def s0In_10 : List Int := [94385350295271, 94389524877292, 94397502170453, 94408651389587, 94422064766711, 94436633482949, 94451143215359, 94464381695191, 94475249418270, 94482864110037, 94486649782350, 94486402234873, 94482324577944, 94475028668780, 94465501079287, 94455035144333]
private lemma lenIn_c_10 : allPos s0In_10 = true ∧ sumCellLen512 false 160 s0In_10 ≤ 18546116222890 := by decide +kernel
private lemma lenIn_i_10 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((176 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18546116222890 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_10 160 176 18546116222890 rfl (by decide) lenIn_c_10
private def s0In_11 : List Int := [94445133532713, 94437388398159, 94433348280836, 94434382336724, 94441553041300, 94455508160117, 94476401515001, 94503849974817, 94536931336547, 94574224546372, 94613890322059, 94653786947031, 94691613100440, 94725067299290, 94752012051575, 94770630269063]
private lemma lenIn_c_11 : allPos s0In_11 = true ∧ sumCellLen512 false 176 s0In_11 ≤ 18567996777817 := by decide +kernel
private lemma lenIn_i_11 : ∫ u in ((2 * (176 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18567996777817 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_11 176 192 18567996777817 rfl (by decide) lenIn_c_11
private def s0In_12 : List Int := [94779561915768, 94778010235781, 94765809115421, 94743446017798, 94712038271954, 94673264040446, 94629252767117, 94582443037049, 94535418321578, 94490732816045, 94450740368198, 94417439263300, 94392344397660, 94376396235831, 94369913083602, 94372589857240]
private lemma lenIn_c_12 : allPos s0In_12 = true ∧ sumCellLen512 false 192 s0In_12 ≤ 18569513162777 := by decide +kernel
private lemma lenIn_i_12 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((208 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18569513162777 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_12 192 208 18569513162777 rfl (by decide) lenIn_c_12
private def s0In_13 : List Int := [94383542964789, 94401397413834, 94424409103857, 94450612670333, 94477983418191, 94504600931035, 94528801931880, 94549310893627, 94565338684364, 94576642046832, 94583539766475, 94586884743117, 94587994573985, 94588546404672, 94590444440264, 94595670406497]
private lemma lenIn_c_13 : allPos s0In_13 = true ∧ sumCellLen512 false 208 s0In_13 ≤ 18561227989348 := by decide +kernel
private lemma lenIn_i_13 : ∫ u in ((2 * (208 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18561227989348 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_13 208 224 18561227989348 rfl (by decide) lenIn_c_13
private def s0In_14 : List Int := [94606128259497, 94623494496506, 94649084561051, 94683744199798, 94727772426753, 94780880235316, 94842186628550, 94910251128712, 94983139841344, 95058520466104, 95133780386075, 95206161096924, 95272901706040, 95331383992762, 95379271545713, 95414635788843]
private lemma lenIn_c_14 : allPos s0In_14 = true ∧ sumCellLen512 false 224 s0In_14 ≤ 18649627362187 := by decide +kernel
private lemma lenIn_i_14 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((240 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18649627362187 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_14 224 240 18649627362187 rfl (by decide) lenIn_c_14
private def s0In_15 : List Int := [95436062291661, 95442731663864, 95434470568469, 95411769934441, 95375769243768, 95328207700195, 95271345010107, 95207856261685, 95140706810370, 95073014057373, 95007903455887, 94948366010080, 94897123993509, 94856510733797, 94828369226590, 94813973204074]
private lemma lenIn_c_15 : allPos s0In_15 = true ∧ sumCellLen512 false 240 s0In_15 ≤ 18684815228039 := by decide +kernel
private lemma lenIn_i_15 : ∫ u in ((2 * (240 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (18684815228039 : ℝ) / scaleR :=
  int_norm_strandVel_chunk_le_of_bound_512 false s0In_15 240 256 18684815228039 rfl (by decide) lenIn_c_15
private lemma p_0_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((32 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37134805446325 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_0 lenIn_i_1
  convert h using 1; ring
private lemma p_0_1 : ∫ u in ((2 * (32 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37252240178545 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_2 lenIn_i_3
  convert h using 1; ring
private lemma p_0_2 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((96 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37202262184518 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_4 lenIn_i_5
  convert h using 1; ring
private lemma p_0_3 : ∫ u in ((2 * (96 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37121887106916 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_6 lenIn_i_7
  convert h using 1; ring
private lemma p_0_4 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((160 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37063597557201 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_8 lenIn_i_9
  convert h using 1; ring
private lemma p_0_5 : ∫ u in ((2 * (160 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37114113000707 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_10 lenIn_i_11
  convert h using 1; ring
private lemma p_0_6 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((224 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37130741152125 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_12 lenIn_i_13
  convert h using 1; ring
private lemma p_0_7 : ∫ u in ((2 * (224 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (37334442590226 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) lenIn_i_14 lenIn_i_15
  convert h using 1; ring
private lemma p_1_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((64 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (74387045624870 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_0 p_0_1
  convert h using 1; ring
private lemma p_1_1 : ∫ u in ((2 * (64 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (74324149291434 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_2 p_0_3
  convert h using 1; ring
private lemma p_1_2 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((192 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (74177710557908 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_4 p_0_5
  convert h using 1; ring
private lemma p_1_3 : ∫ u in ((2 * (192 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (74465183742351 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_0_6 p_0_7
  convert h using 1; ring
private lemma p_2_0 : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((128 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (148711194916304 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_0 p_1_1
  convert h using 1; ring
private lemma p_2_1 : ∫ u in ((2 * (128 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (148642894300259 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_1_2 p_1_3
  convert h using 1; ring
lemma strandLen_in_partA : ∫ u in ((2 * (0 : ℝ)) * Real.pi / (512 : ℝ))..((2 * ((256 : ℕ) : ℝ)) * Real.pi / (512 : ℝ)), ‖strandVel false 1 u‖ ≤ (297354089216563 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) p_2_0 p_2_1
  convert h using 1; ring

end TightKnotC22b
