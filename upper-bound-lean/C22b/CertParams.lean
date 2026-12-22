module

public import C22b.IntervalArith
import C22b.Thickness


@[expose] public section

namespace TightKnotC22b

def paramP : ℕ := 16
def paramQ : ℕ := 1
def paramK : ℕ := 10
def D11 : ℕ := 1000000000

def R_num : Int := 2850558433
def b_num : Int := 337165678
def lam_num : Int := 998500000
def lam_den : ℕ := 1000000000

def Qout_num : Int := 15
def Qout_den : ℕ := 1
def Qin_num : Int := 3
def clear_num : Int := 21
def clear_den : ℕ := 10

def aOutNums : List Int := [6014603, -1914109426, -1366496, -1968013, 608083, 1474967, -1642773, -1393138, 893960, 1065140, -696171]
def bOutNums : List Int := [1912406820, 737270, -726018, 1516707, -457665, 872045, -259637, 212229, -797428, 524655]
def tOutNums : List Int := [-2261700, 11753883, -1065462, 3216242, -1759987, 1884140, -1721835, 503696, -509594, 520853]

def aInNums : List Int := [-881943, 96381920, 2878352, 3126334, -1502320, -152005, 1049728, -54721, -15948, 70620, -82330]
def bInNums : List Int := [-108141192, -2724767, -1461368, 161920, 147170, -1303646, 148335, -290694, 11914, 28918]
def tInNums : List Int := [-9037879, 13543751, -3593966, 734308, 7642122, -1640586, 920121, -268027, 7634, 178483]

lemma D11_pos : (0 : ℝ) < (D11 : ℝ) := by unfold D11; norm_num
lemma lam_den_pos : (0 : ℝ) < (lam_den : ℝ) := by unfold lam_den; norm_num

noncomputable def cN : ℝ := (paramP : ℝ) / (paramQ : ℝ)
noncomputable def cR : ℝ := (R_num : ℝ) / (D11 : ℝ)
noncomputable def cb : ℝ := (b_num : ℝ) / (D11 : ℝ)
noncomputable def clam : ℝ := (lam_num : ℝ) / (lam_den : ℝ)
noncomputable def ch : ℝ := (cN - 1) * cb
noncomputable def cs_rad : ℝ := Real.sqrt (cR ^ 2 + ch ^ 2)
noncomputable def chs : ℝ := ch / cs_rad
noncomputable def cRs : ℝ := cR / cs_rad
noncomputable def cinvN : ℝ := (paramQ : ℝ) / (paramP : ℝ)

noncomputable def cQout : ℝ := (Qout_num : ℝ) / (Qout_den : ℝ)
noncomputable def cQin : ℝ := (Qin_num : ℝ)
noncomputable def cClear : ℝ := (clear_num : ℝ) / (clear_den : ℝ)

def aOut0 : Int := aOutNums.headD 0
def aOutTail : List Int := aOutNums.tail
def aIn0 : Int := aInNums.headD 0
def aInTail : List Int := aInNums.tail

def N_iv : Iv := Iv.ofRat paramP paramQ
def R_iv : Iv := Iv.ofRat R_num D11
def b_iv : Iv := Iv.ofRat b_num D11
def lam_iv : Iv := Iv.ofRat lam_num lam_den
def h_iv : Iv := (N_iv.sub (Iv.ofInt 1)).mul b_iv
def s_iv : Iv := ⟨1634103204556488, 1634103204556502⟩
def hs_iv : Iv := h_iv.divPos s_iv
def Rs_iv : Iv := R_iv.divPos s_iv
def invN_iv : Iv := Iv.ofRat paramQ paramP
def invN2_iv : Iv := invN_iv.sq

lemma mem_N_iv : N_iv.Mem cN := by unfold N_iv cN; exact Iv.mem_ofRat _ (by decide)
lemma mem_R_iv : R_iv.Mem cR := by unfold R_iv cR; exact Iv.mem_ofRat _ (by decide)
lemma mem_b_iv : b_iv.Mem cb := by unfold b_iv cb; exact Iv.mem_ofRat _ (by decide)
lemma mem_lam_iv : lam_iv.Mem clam := by unfold lam_iv clam; exact Iv.mem_ofRat _ (by decide)
lemma mem_invN_iv : invN_iv.Mem cinvN := by unfold invN_iv cinvN; exact Iv.mem_ofRat _ (by decide)
lemma mem_invN2_iv : invN2_iv.Mem (cinvN * cinvN) := Iv.mem_sq mem_invN_iv
lemma mem_h_iv : h_iv.Mem ch := by
  unfold h_iv ch; exact Iv.mem_mul (Iv.mem_sub mem_N_iv (by simpa using Iv.mem_ofInt 1)) mem_b_iv

private lemma s_iv_lo_pos : 0 < s_iv.lo := by decide
private lemma s_iv_lo_sq : s_iv.lo * s_iv.lo ≤ ((R_iv.sq).add (h_iv.sq)).lo * SCALE := by decide
private lemma s_iv_hi_sq : ((R_iv.sq).add (h_iv.sq)).hi * SCALE ≤ s_iv.hi * s_iv.hi := by decide
private lemma s_iv_hi_nn : 0 ≤ s_iv.hi := by decide

lemma mem_s_iv : s_iv.Mem cs_rad := by
  have hs2 : ((R_iv.sq).add (h_iv.sq)).Mem (cR ^ 2 + ch ^ 2) := by
    have h1 := Iv.mem_add (Iv.mem_sq mem_R_iv) (Iv.mem_sq mem_h_iv)
    rwa [← sq, ← sq] at h1
  unfold cs_rad
  exact Iv.mem_sqrt_cert hs2 s_iv_lo_pos.le s_iv_hi_nn s_iv_lo_sq s_iv_hi_sq

lemma mem_hs_iv : hs_iv.Mem chs := Iv.mem_divPos mem_h_iv mem_s_iv s_iv_lo_pos
lemma mem_Rs_iv : Rs_iv.Mem cRs := Iv.mem_divPos mem_R_iv mem_s_iv s_iv_lo_pos

def aOutIv : List Iv := aOutTail.map (fun p => Iv.ofRat p D11)
def bOutIv : List Iv := bOutNums.map (fun p => Iv.ofRat p D11)
def tOutIv : List Iv := tOutNums.map (fun p => Iv.ofRat p D11)
def aInIv : List Iv := aInTail.map (fun p => Iv.ofRat p D11)
def bInIv : List Iv := bInNums.map (fun p => Iv.ofRat p D11)
def tInIv : List Iv := tInNums.map (fun p => Iv.ofRat p D11)

def R_iv_lit : Iv := ⟨802360868541039, 802360868541040⟩
def lam_iv_lit : Iv := ⟨281052764245590, 281052764245591⟩
def h_iv_lit : Iv := ⟨1423555520440230, 1423555520440245⟩
def hs_iv_lit : Iv := ⟨245208047964748, 245208047964753⟩
def Rs_iv_lit : Iv := ⟨138207003178495, 138207003178498⟩
def invN_iv_lit : Iv := ⟨17592186044416, 17592186044416⟩
def invN2_iv_lit : Iv := ⟨1099511627776, 1099511627776⟩
def aOut0_iv_lit : Iv := ⟨1692960239348, 1692960239349⟩
def aIn0_iv_lit : Iv := ⟨-248244885386, -248244885385⟩
def aOutIvLit : List Iv := [⟨-538773906104998, -538773906104997⟩, ⟨-384634429776, -384634429775⟩, ⟨-553946413342, -553946413341⟩, ⟨171160148263, 171160148264⟩, ⟨415166301973, 415166301974⟩, ⟨-462399491916, -462399491915⟩, ⟨-392133486105, -392133486104⟩, ⟨251627370180, 251627370181⟩, ⟨299810256693, 299810256694⟩, ⟨-195954716012, -195954716011⟩]
def bOutIvLit : List Iv := [⟨538294665120799, 538294665120800⟩, ⟨207523056079, 207523056080⟩, ⟨-204355899642, -204355899641⟩, ⟨426915067501, 426915067502⟩, ⟨-128821245217, -128821245216⟩, ⟨245458846065, 245458846066⟩, ⟨-73081318529, -73081318528⟩, ⟨59737152832, 59737152833⟩, ⟨-224456027729, -224456027728⟩, ⟨147677253906, 147677253907⟩]
def tOutIvLit : List Iv := [⟨-636611954827, -636611954826⟩, ⟨3308423943684, 3308423943685⟩, ⟨-299900891637, -299900891636⟩, ⟨905291642045, 905291642046⟩, ⟨-495392299837, -495392299836⟩, ⟨530338262619, 530338262620⟩, ⟨-484653466525, -484653466524⟩, ⟨141777819869, 141777819870⟩, ⟨-143437959282, -143437959281⟩, ⟨146607086044, 146607086045⟩]
def aInIvLit : List Iv := [⟨27129098687328, 27129098687329⟩, ⟨810184062165, 810184062166⟩, ⟨879984789839, 879984789840⟩, ⟨-422865487012, -422865487011⟩, ⟨-42785603835, -42785603834⟩, ⟨295472164352, 295472164353⟩, ⟨-15402592201, -15402592200⟩, ⟨-4488962929, -4488962928⟩, ⟨19877762855, 19877762856⟩, ⟨-23173834833, -23173834832⟩]
def bInIvLit : List Iv := [⟨-30439039499663, -30439039499662⟩, ⟨-766953727867, -766953727866⟩, ⟨-411338523766, -411338523765⟩, ⟨45576428228, 45576428229⟩, ⟨41424672322, 41424672323⟩, ⟨-366943727489, -366943727488⟩, ⟨41752590670, 41752590671⟩, ⟨-81823086880, -81823086879⟩, ⟨3353492872, 3353492873⟩, ⟨8139693376, 8139693377⟩]
def tInIvLit : List Iv := [⟨-2543936781039, -2543936781038⟩, ⟨3812226997299, 3812226997300⟩, ⟨-1011611496149, -1011611496148⟩, ⟨206689327198, 206689327199⟩, ⟨2151066111969, 2151066111970⟩, ⟨-461783906142, -461783906141⟩, ⟨258991037045, 258991037046⟩, ⟨-75442893583, -75442893582⟩, ⟨2148779972, 2148779973⟩, ⟨50238498268, 50238498269⟩]

lemma scalar_iv_lit_eq :
    R_iv_lit = R_iv ∧ lam_iv_lit = lam_iv ∧ h_iv_lit = h_iv ∧
    hs_iv_lit = hs_iv ∧ Rs_iv_lit = Rs_iv ∧ invN_iv_lit = invN_iv ∧
    invN2_iv_lit = invN2_iv ∧ aOut0_iv_lit = Iv.ofRat aOut0 D11 ∧
    aIn0_iv_lit = Iv.ofRat aIn0 D11 := by decide

lemma list_iv_lit_eq :
    aOutIvLit = aOutIv ∧ bOutIvLit = bOutIv ∧ tOutIvLit = tOutIv ∧
    aInIvLit = aInIv ∧ bInIvLit = bInIv ∧ tInIvLit = tInIv := by decide

end TightKnotC22b
