import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (-655360) (327680) (131072) (65536) (327680) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨14,0⟩ ⟨0,0⟩ ⟨1,-16⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-128⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,-127⟩ 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-64⟩ 3) .skip)))))
private theorem c_1 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (327680) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 3)) (.splitX3 (.leaf ⟨-2,47⟩ ⟨0,0⟩ ⟨64,0⟩ 5) .skip)))
private theorem c_2 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (294912) (868352) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨-6,65⟩ ⟨0,0⟩ ⟨136,4⟩ 5) (.splitX2 (.leaf ⟨-3,33⟩ ⟨0,0⟩ ⟨76,2⟩ 7) .skip)) (.leaf ⟨-4,24⟩ ⟨1,0⟩ ⟨146,20⟩ 5)) (.splitY3 (.leaf ⟨-13,66⟩ ⟨0,0⟩ ⟨148,16⟩ 4) .skip)) .skip))
private theorem c_3 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (294912) (901120) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (294912) (884736) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-2,63⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-2,32⟩ ⟨0,0⟩ ⟨69,2⟩ 5)) (.splitY3 (.leaf ⟨7,63⟩ ⟨0,0⟩ ⟨126,-2⟩ 5) (.leaf ⟨6,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-3,22⟩ ⟨1,0⟩ ⟨166,26⟩ 5) .skip) .skip) .skip)))
private theorem c_5 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (360448) (884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (327680) (884736) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (327680) (851968) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (-589824) (458752) (65536) (65536) (327680) (851968) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-655360) (458752) (131072) (65536) (327680) (851968) (65536) (65536) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_0 t_9
private theorem c_10 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (327680) (851968) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) .skip) .skip) .skip)
private theorem c_11 : checkTwoVarTree true (-655360) (327680) (131072) (65536) (458752) (851968) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨19,122⟩ ⟨0,0⟩ ⟨128,4⟩ 4) (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨32,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,-62⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-126⟩ 3) .skip)))
private theorem c_12 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (425984) (802816) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-63⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,42⟩ ⟨0,0⟩ ⟨68,2⟩ 3) (.leaf ⟨0,41⟩ ⟨0,0⟩ ⟨78,4⟩ 5)) (.splitY3 (.leaf ⟨11,29⟩ ⟨1,0⟩ ⟨186,-16⟩ 7) (.splitY2 .skip (.leaf ⟨-5,63⟩ ⟨0,0⟩ ⟨136,24⟩ 8)))) .skip))
private theorem c_13 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (425984) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (425984) (819200) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-128⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨27,88⟩ ⟨0,0⟩ ⟨138,-16⟩ 3) (.leaf ⟨5,70⟩ ⟨0,0⟩ ⟨124,2⟩ 4)) (.splitY3 (.leaf ⟨7,74⟩ ⟨0,0⟩ ⟨128,4⟩ 4) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6)))) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨19,62⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip) .skip) .skip)))
private theorem c_15 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (491520) (819200) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (458752) (819200) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (-589824) (458752) (65536) (65536) (458752) (819200) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-655360) (458752) (131072) (65536) (458752) (819200) (65536) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-2,65⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) .skip) .skip)) .skip) .skip) .skip)
private theorem c_19 : checkTwoVarTree true (-655360) (458752) (131072) (65536) (458752) (884736) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-655360) (458752) (131072) (65536) (458752) (851968) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_11 t_20
private theorem c_21 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (458752) (851968) (65536) (65536) t_21 = true := combine_splitY2 (by decide) c_11 c_20
private def t_22 : TwoVarTree := .splitX3 t_10 t_21
private theorem c_22 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (393216) (851968) (131072) (65536) t_22 = true := combine_splitX3 (by decide) c_10 c_21

def s3_tree_34 : TwoVarTree := t_22
theorem s3_cert_34 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (393216) (851968) (131072) (65536) s3_tree_34 = true := c_22

end DualSmale
