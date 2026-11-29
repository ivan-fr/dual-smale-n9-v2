import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-851968) (196608) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_1 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-851968) (196608) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-6,-27⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-7,-48⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))))
private theorem c_2 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-851968) (196608) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-851968) (196608) (65536) (65536) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-851968) (196608) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_5 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-851968) (196608) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-3,-13⟩ ⟨0,0⟩ 4)
private theorem c_6 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-851968) (163840) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,3⟩ ⟨218,-34⟩ ⟨-1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨108,16⟩ ⟨1,-6⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨80,6⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨0,2⟩ ⟨65,11⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨0,-3⟩ 2))) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 6))) (.leaf ⟨128,0⟩ ⟨-3,-15⟩ ⟨0,0⟩ 1))
private theorem c_7 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-851968) (229376) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-851968) (196608) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-851968) (196608) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_10 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-851968) (196608) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨218,32⟩ ⟨0,-3⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨206,32⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 2))) (.leaf ⟨1,3⟩ ⟨16,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,-78⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨106,16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)))
private theorem c_11 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-851968) (196608) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-851968) (196608) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-851968) (196608) (65536) (65536) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-3,-13⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_14 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-851968) (196608) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_15 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-851968) (196608) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-851968) (196608) (65536) (65536) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (196608) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨33,91⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨23,64⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_18 : checkTwoVarTree true (163840) (933888) (32768) (16384) (-851968) (196608) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨16,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨216,90⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_19 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-851968) (163840) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨14,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨84,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_20 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-851968) (229376) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (163840) (966656) (32768) (16384) (-851968) (196608) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (163840) (950272) (32768) (32768) (-851968) (196608) (65536) (65536) t_22 = true := combine_splitY2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨19,-61⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨45,-120⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,47⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_23 : checkTwoVarTree true (229376) (933888) (32768) (16384) (-851968) (196608) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,90⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨212,88⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨214,90⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_24 : checkTwoVarTree true (229376) (966656) (32768) (16384) (-851968) (196608) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (229376) (950272) (32768) (32768) (-851968) (196608) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (196608) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_27 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-851968) (196608) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_28 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-851968) (196608) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-851968) (196608) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-851968) (196608) (65536) (65536) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitX2 t_17 t_30
private theorem c_31 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-851968) (196608) (65536) (65536) t_31 = true := combine_splitX2 (by decide) c_17 c_30
private def t_32 : TwoVarTree := .splitY2 t_4 t_31
private theorem c_32 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-851968) (196608) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_4 c_31

def s3_tree_191 : TwoVarTree := t_32
theorem s3_cert_191 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-851968) (196608) (65536) (65536) s3_tree_191 = true := c_32

end DualSmale
