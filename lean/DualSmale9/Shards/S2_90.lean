import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree false (65536) (851968) (65536) (65536) (-851968) (-327680) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-1,-15⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree false (196608) (851968) (65536) (65536) (-851968) (-327680) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-851968) (-327680) (65536) (65536) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_3 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-851968) (-327680) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨128,0⟩ ⟨3,-12⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨128,0⟩ ⟨3,-12⟩ ⟨0,0⟩ 2)))
private theorem c_4 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-851968) (-327680) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨32,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨64,0⟩ ⟨-1,-7⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨128,0⟩ ⟨-2,-13⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_5 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-851968) (-327680) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨32,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨17,42⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_6 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-851968) (-327680) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-851968) (-327680) (65536) (65536) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-851968) (-327680) (65536) (65536) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_3 t_8
private theorem c_9 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-851968) (-327680) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨3,-25⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨128,0⟩ ⟨-1,-15⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_10 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-851968) (-327680) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨6,-23⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,-55⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_11 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-851968) (-327680) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨17,-73⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨21,-71⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨31,-107⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_12 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-851968) (-327680) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-851968) (-327680) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-851968) (-327680) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨3,-24⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨53,116⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨52,117⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨43,100⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨42,113⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_15 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-851968) (-360448) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨52,-117⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨29,68⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_16 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-851968) (-294912) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-851968) (-327680) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨12,43⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,6⟩ ⟨128,-10⟩ ⟨1,0⟩ 4)) (.leaf ⟨18,43⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_18 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-851968) (-327680) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-851968) (-327680) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨13,51⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨17,-62⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 2)))
private theorem c_20 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-851968) (-327680) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-851968) (-327680) (65536) (65536) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_14 t_21
private theorem c_22 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-851968) (-327680) (65536) (65536) t_22 = true := combine_splitY2 (by decide) c_14 c_21
private def t_23 : TwoVarTree := .splitX2 t_9 t_22
private theorem c_23 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-851968) (-327680) (65536) (65536) t_23 = true := combine_splitX2 (by decide) c_9 c_22
private def t_24 : TwoVarTree := .splitY2 t_2 t_23
private theorem c_24 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-327680) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_2 c_23

def s2_tree_90 : TwoVarTree := t_24
theorem s2_cert_90 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-327680) (65536) (65536) s2_tree_90 = true := c_24

end DualSmale
