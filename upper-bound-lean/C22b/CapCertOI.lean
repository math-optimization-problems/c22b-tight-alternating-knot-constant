module

public import C22b.CapCertOI0
public import C22b.CapCertOI1
public import C22b.CapCertOI2
public import C22b.CapCertOI3
public import C22b.CapCertOI4
public import C22b.CapCertOI5
public import C22b.CapCertOI6
public import C22b.CapCertOI7
public import C22b.CapCertOI8
import C22b.CapCertIO


@[expose] public section

namespace TightKnotC22b

private lemma oip_nd_0 : ∀ φ u : ℝ, (⟨438648898016278, 442102826347115⟩ : Iv).Mem φ → (⟨0, 79164837199872⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_sub_7 oip_sub_8
private lemma oip_nd_1 : ∀ φ u : ℝ, (⟨435194969685441, 442102826347115⟩ : Iv).Mem φ → (⟨0, 79164837199872⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_6 oip_nd_0
private lemma oip_nd_2 : ∀ φ u : ℝ, (⟨438648898016278, 442102826347115⟩ : Iv).Mem φ → (⟨79164837199872, 158329674399744⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_sub_10 oip_sub_11
private lemma oip_nd_3 : ∀ φ u : ℝ, (⟨435194969685441, 442102826347115⟩ : Iv).Mem φ → (⟨79164837199872, 158329674399744⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_9 oip_nd_2
private lemma oip_nd_4 : ∀ φ u : ℝ, (⟨435194969685441, 442102826347115⟩ : Iv).Mem φ → (⟨0, 158329674399744⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_nd_1 oip_nd_3
private lemma oip_nd_5 : ∀ φ u : ℝ, (⟨428287113023767, 442102826347115⟩ : Iv).Mem φ → (⟨0, 158329674399744⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_5 oip_nd_4
private lemma oip_nd_6 : ∀ φ u : ℝ, (⟨438648898016278, 442102826347115⟩ : Iv).Mem φ → (⟨158329674399744, 237494511599616⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_sub_14 oip_sub_15
private lemma oip_nd_7 : ∀ φ u : ℝ, (⟨435194969685441, 442102826347115⟩ : Iv).Mem φ → (⟨158329674399744, 237494511599616⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_13 oip_nd_6
private lemma oip_nd_8 : ∀ φ u : ℝ, (⟨438648898016278, 442102826347115⟩ : Iv).Mem φ → (⟨237494511599616, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_sub_17 oip_sub_18
private lemma oip_nd_9 : ∀ φ u : ℝ, (⟨435194969685441, 442102826347115⟩ : Iv).Mem φ → (⟨237494511599616, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_16 oip_nd_8
private lemma oip_nd_10 : ∀ φ u : ℝ, (⟨435194969685441, 442102826347115⟩ : Iv).Mem φ → (⟨158329674399744, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_nd_7 oip_nd_9
private lemma oip_nd_11 : ∀ φ u : ℝ, (⟨428287113023767, 442102826347115⟩ : Iv).Mem φ → (⟨158329674399744, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_12 oip_nd_10
private lemma oip_nd_12 : ∀ φ u : ℝ, (⟨428287113023767, 442102826347115⟩ : Iv).Mem φ → (⟨0, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_nd_5 oip_nd_11
private lemma oip_nd_13 : ∀ φ u : ℝ, (⟨414471399700420, 442102826347115⟩ : Iv).Mem φ → (⟨0, 316659348799488⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_4 oip_nd_12
private lemma oip_nd_14 : ∀ φ u : ℝ, (⟨428287113023767, 442102826347115⟩ : Iv).Mem φ → (⟨316659348799488, 474989023199232⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_20 oip_sub_21
private lemma oip_nd_15 : ∀ φ u : ℝ, (⟨428287113023767, 442102826347115⟩ : Iv).Mem φ → (⟨316659348799488, 633318697598976⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_nd_14 oip_sub_22
private lemma oip_nd_16 : ∀ φ u : ℝ, (⟨414471399700420, 442102826347115⟩ : Iv).Mem φ → (⟨316659348799488, 633318697598976⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_19 oip_nd_15
private lemma oip_nd_17 : ∀ φ u : ℝ, (⟨414471399700420, 442102826347115⟩ : Iv).Mem φ → (⟨0, 633318697598976⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_nd_13 oip_nd_16
private lemma oip_nd_18 : ∀ φ u : ℝ, (⟨386839973053725, 442102826347115⟩ : Iv).Mem φ → (⟨0, 633318697598976⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_3 oip_nd_17
private lemma oip_nd_19 : ∀ φ u : ℝ, (⟨386839973053725, 442102826347115⟩ : Iv).Mem φ → (⟨0, 1266637395197952⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_nd_18 oip_sub_23
private lemma oip_nd_20 : ∀ φ u : ℝ, (⟨331577119760336, 442102826347115⟩ : Iv).Mem φ → (⟨0, 1266637395197952⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_2 oip_nd_19
private lemma oip_nd_21 : ∀ φ u : ℝ, (⟨331577119760336, 442102826347115⟩ : Iv).Mem φ → (⟨0, 2533274790395904⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinY oip_nd_20 oip_sub_24
private lemma oip_nd_22 : ∀ φ u : ℝ, (⟨221051413173557, 442102826347115⟩ : Iv).Mem φ → (⟨0, 2533274790395904⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_1 oip_nd_21
private lemma oip_nd_23 : ∀ φ u : ℝ, (⟨0, 442102826347115⟩ : Iv).Mem φ → (⟨0, 2533274790395904⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 :=
  cover2D_joinX oip_sub_0 oip_nd_22
lemma capCert_OI_pos : ∀ φ u : ℝ, (⟨0, (capθ_iv true).hi⟩ : Iv).Mem φ → (⟨0, 9 * SCALE⟩ : Iv).Mem u → (false = true → Real.pi ≤ capQ true * (capΘ true - φ) + vMaxReal true * u) → φ ≤ capΘ true → 0 ≤ u → 4 < ‖bfPos true 1 φ - strandPos false 1 u‖ ^ 2 := oip_nd_23

end TightKnotC22b
