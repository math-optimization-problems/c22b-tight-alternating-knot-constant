module

public import C22b.SuperhelixLenInA
public import C22b.SuperhelixLenInB
public import C22b.FlatCover
import C22b.SuperhelixDistOI2b1

@[expose] public section

open Real MeasureTheory

namespace TightKnotC22b

lemma strandLen_in_le :
    ∫ u in (0 : ℝ)..(2 * Real.pi), ‖strandVel false 1 u‖ ≤ (663545009717210 : ℝ) / scaleR := by
  have h := combine_int_le (continuous_norm_strandVel false 1) strandLen_in_partA strandLen_in_partB
  have h0 : (2 * (0 : ℝ)) * Real.pi / (512 : ℝ) = 0 := by norm_num
  have h1 : (2 * ((512 : ℕ) : ℝ)) * Real.pi / (512 : ℝ) = 2 * Real.pi := by push_cast; ring
  rw [h0, h1] at h
  convert h using 1; ring

def Curv1DProp (isOuter : Bool) (v2Max : Int) (u : ℝ) : Prop :=
  0 < ‖strandVel isOuter 1 u‖ ∧
  ‖strandVel isOuter 1 u‖ ^ 2 ≤ (v2Max : ℝ) / scaleR ∧
  ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ < ‖strandVel isOuter 1 u‖ ^ 3 ∧
  (4 / 5 : ℝ) < clam * strandRad isOuter u

def v2MaxOut : Int := 996911453166691
def v2MaxIn : Int := 56893283748279

private lemma curvOut_512_0 : checkCurv512Range true v2MaxOut 0 128 = true := by decide +kernel
private lemma curvOut_512_1 : checkCurv512Range true v2MaxOut 128 128 = true := by decide +kernel
private lemma curvOut_512_2 : checkCurv512Range true v2MaxOut 256 128 = true := by decide +kernel
private lemma curvOut_512_3 : checkCurv512Range true v2MaxOut 384 128 = true := by decide +kernel

private lemma curvIn_512_0 : checkCurv512Range false v2MaxIn 0 128 = true := by decide +kernel
private lemma curvIn_512_1 : checkCurv512Range false v2MaxIn 128 128 = true := by decide +kernel
private lemma curvIn_512_2 : checkCurv512Range false v2MaxIn 256 128 = true := by decide +kernel
private lemma curvIn_512_3 : checkCurv512Range false v2MaxIn 384 128 = true := by decide +kernel

private lemma curv1d_all_of_512 (isOuter : Bool) (v2Max : Int)
    (h0 : checkCurv512Range isOuter v2Max 0 128 = true)
    (h1 : checkCurv512Range isOuter v2Max 128 128 = true)
    (h2 : checkCurv512Range isOuter v2Max 256 128 = true)
    (h3 : checkCurv512Range isOuter v2Max 384 128 = true)
    (u : ℝ) : Curv1DProp isOuter v2Max u := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set m : ℤ := ⌊u / (2 * Real.pi)⌋
  set u' : ℝ := u - (m : ℝ) * (2 * Real.pi)
  have hu'_lo : 0 ≤ u' := by
    have hfl := Int.floor_le (u / (2 * Real.pi))
    have hmul := (le_div_iff₀ h2pi).mp hfl
    dsimp only [u', m]; linarith
  have hu'_hi : u' < 2 * Real.pi := by
    have hfl := Int.lt_floor_add_one (u / (2 * Real.pi))
    have hmul := (div_lt_iff₀ h2pi).mp hfl
    dsimp only [u', m]; linarith
  have hstep : 0 < 2 * Real.pi / 512 := by positivity
  set k : ℕ := ⌊u' / (2 * Real.pi / 512)⌋₊
  have hk_lt : k < 512 := by
    have hq : u' / (2 * Real.pi / 512) < 512 := by
      rw [div_lt_iff₀ hstep]; linarith
    exact (Nat.floor_lt (div_nonneg hu'_lo hstep.le)).mpr (by simpa using hq)
  have hlo_k : (k : ℝ) * (2 * Real.pi / 512) ≤ u' := by
    have hfl := Nat.floor_le (div_nonneg hu'_lo hstep.le)
    exact (le_div_iff₀ hstep).mp hfl
  have hhi_k : u' ≤ ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / 512) := by
    have hfl := Nat.lt_floor_add_one (u' / (2 * Real.pi / 512))
    have hmul : u' < ((k : ℝ) + 1) * (2 * Real.pi / 512) := (div_lt_iff₀ hstep).mp hfl
    push_cast; linarith
  have hchk : checkCurvLeaf512 isOuter v2Max k = true := by
    by_cases c1 : k < 128
    · exact checkCurv512Range_sound isOuter v2Max 128 0 k h0 (by omega) (by omega)
    · by_cases c2 : k < 256
      · exact checkCurv512Range_sound isOuter v2Max 128 128 k h1 (by omega) (by omega)
      · by_cases c3 : k < 384
        · exact checkCurv512Range_sound isOuter v2Max 128 256 k h2 (by omega) (by omega)
        · exact checkCurv512Range_sound isOuter v2Max 128 384 k h3 (by omega) (by omega)
  have hp := checkCurvLeaf512_sound isOuter k hk_lt hchk hlo_k hhi_k
  have hu_eq : u = u' + (m : ℝ) * (2 * Real.pi) := by dsimp only [u']; ring
  unfold Curv1DProp
  rw [hu_eq, norm_strandVel_shift, norm_cross3_strandVel_Acc_shift, strandRad_add_int_two_pi]
  exact hp

theorem strand_curv_speed_rad (isOuter : Bool) {cs : Int} (hcs : cs = 1 ∨ cs = -1) (u : ℝ) :
    0 < ‖strandVel isOuter cs u‖ ∧
    ‖strandVel isOuter cs u‖ ≤ (if isOuter then (190 / 100 : ℝ) else (46 / 100 : ℝ)) ∧
    ‖cross3 (strandVel isOuter cs u) (strandAcc isOuter cs u)‖ < ‖strandVel isOuter cs u‖ ^ 3 ∧
    (4 / 5 : ℝ) < clam * strandRad isOuter u := by
  have hv_eq : ‖strandVel isOuter cs u‖ = ‖strandVel isOuter 1 u‖ := by
    rcases hcs with rfl | rfl
    · rfl
    · exact norm_strandVel_neg_cs isOuter u
  have hc_eq : ‖cross3 (strandVel isOuter cs u) (strandAcc isOuter cs u)‖ =
      ‖cross3 (strandVel isOuter 1 u) (strandAcc isOuter 1 u)‖ := by
    rcases hcs with rfl | rfl
    · rfl
    · exact norm_cross3_strandVel_Acc_neg_cs isOuter u
  rw [hv_eq, hc_eq]
  cases isOuter
  · obtain ⟨hp, hv2, hcu, hrad⟩ := curv1d_all_of_512 false v2MaxIn curvIn_512_0 curvIn_512_1 curvIn_512_2 curvIn_512_3 u
    have hsq : ‖strandVel false 1 u‖ ^ 2 ≤ (46 / 100 : ℝ) ^ 2 := by
      have hnum : (v2MaxIn : ℝ) / scaleR ≤ (46 / 100 : ℝ) ^ 2 := by
        unfold v2MaxIn scaleR SCALE; norm_num
      exact hv2.trans hnum
    refine ⟨hp, ?_, hcu, hrad⟩
    simp only [Bool.false_eq_true, ↓reduceIte]; nlinarith [norm_nonneg (strandVel false 1 u)]
  · obtain ⟨hp, hv2, hcu, hrad⟩ := curv1d_all_of_512 true v2MaxOut curvOut_512_0 curvOut_512_1 curvOut_512_2 curvOut_512_3 u
    have hsq : ‖strandVel true 1 u‖ ^ 2 ≤ (190 / 100 : ℝ) ^ 2 := by
      have hnum : (v2MaxOut : ℝ) / scaleR ≤ (190 / 100 : ℝ) ^ 2 := by
        unfold v2MaxOut scaleR SCALE; norm_num
      exact hv2.trans hnum
    refine ⟨hp, ?_, hcu, hrad⟩
    simp only [↓reduceIte]; nlinarith [norm_nonneg (strandVel true 1 u)]

end TightKnotC22b
