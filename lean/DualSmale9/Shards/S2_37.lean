import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (720896) (-884736) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,-38⟩ ⟨0,0⟩ 3)) (.leaf ⟨52,-67⟩ ⟨0,0⟩ ⟨130,32⟩ 3))) (.leaf ⟨-1,1⟩ ⟨98,-2⟩ ⟨0,-1⟩ 6))) .skip) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip)) (.splitX3 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,125⟩ 7) .skip)) .skip))
private theorem c_1 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (720896) (-819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,125⟩ 4) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,14⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨104,4⟩ ⟨0,0⟩ 5)))) .skip) .skip) (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨15,-62⟩ ⟨0,0⟩ ⟨64,0⟩ 7) .skip)))) .skip)))
private theorem c_2 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (720896) (-819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (720896) (-819200) (65536) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (720896) (-819200) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (720896) (-819200) (65536) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (720896) (-819200) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨124,36⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨124,44⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨102,32⟩ ⟨0,0⟩ 2)) .skip)))) .skip)
private theorem c_7 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (720896) (-819200) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8))) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,-52⟩ ⟨-1,1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) .skip))) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,1⟩ 5)))) .skip)
private theorem c_8 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (720896) (-819200) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (720896) (-819200) (65536) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (720896) (-819200) (65536) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) .skip)))
private theorem c_11 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (720896) (-819200) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (720896) (-819200) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 .skip (.splitX2 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-32⟩ ⟨-1,1⟩ 4) .skip)) .skip)) .skip) .skip)) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-40⟩ ⟨-1,1⟩ 3) .skip) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨130,42⟩ ⟨-1,-1⟩ 3)) .skip))) .skip) (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨96,-38⟩ ⟨-1,0⟩ 4))) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))) (.splitY3 .skip (.splitY2 .skip (.splitX3 (.leaf ⟨64,-22⟩ ⟨0,0⟩ ⟨33,46⟩ 6) .skip))))) .skip)) .skip)
private theorem c_13 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (720896) (-819200) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (720896) (-819200) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_5 t_14
private theorem c_15 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (720896) (-819200) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_5 c_14
private def t_16 : TwoVarTree := .splitY3 t_0 t_15
private theorem c_16 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (720896) (-851968) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_0 c_15

def s2_tree_37 : TwoVarTree := t_16
theorem s2_cert_37 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (720896) (-851968) (65536) (65536) s2_tree_37 = true := c_16

end DualSmale
