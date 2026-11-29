import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (393216) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_1 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (327680) (720896) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_2 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (458752) (688128) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (458752) (753664) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitX3 (.leaf ⟨18,91⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-127⟩ 3)) (.splitX3 (.leaf ⟨5,23⟩ ⟨0,0⟩ ⟨32,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-127⟩ 4)))))
private theorem c_4 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (425984) (753664) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨144,-8⟩ ⟨0,0⟩ ⟨3,-15⟩ 2) (.leaf ⟨8,45⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨26,87⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 3)) (.splitX3 (.leaf ⟨7,22⟩ ⟨0,0⟩ ⟨32,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-124⟩ 4))))
private theorem c_5 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (491520) (737280) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨15,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) .skip) .skip)
private theorem c_6 : checkTwoVarTree true (-458752) (688128) (65536) (32768) (491520) (770048) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨14,61⟩ ⟨0,0⟩ ⟨152,-8⟩ 5) (.leaf ⟨4,11⟩ ⟨1,-2⟩ ⟨154,32⟩ 3)) (.splitY3 (.leaf ⟨13,17⟩ ⟨1,-2⟩ ⟨218,-48⟩ 4) (.splitY2 (.leaf ⟨6,19⟩ ⟨1,-2⟩ ⟨154,6⟩ 2) (.leafQ3 6)))) (.splitX3 (.splitY3 (.leaf ⟨16,45⟩ ⟨0,0⟩ ⟨120,-20⟩ 7) (.splitY2 .skip (.splitX2 (.leaf ⟨3,6⟩ ⟨0,-1⟩ ⟨112,-8⟩ 4) .skip))) (.splitY3 (.splitY2 .skip (.leaf ⟨12,21⟩ ⟨1,-3⟩ ⟨166,-20⟩ 2)) .skip)))
private theorem c_7 : checkTwoVarTree true (-458752) (753664) (65536) (32768) (491520) (770048) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (491520) (770048) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (491520) (753664) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX3 t_4 t_9
private theorem c_10 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (458752) (753664) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-128⟩ 2) (.splitY3 (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨38,-163⟩ 4) .skip)) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-125⟩ 2) (.splitY3 (.leaf ⟨15,61⟩ ⟨0,0⟩ ⟨148,8⟩ 4) .skip)) .skip)) .skip))
private theorem c_11 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (458752) (753664) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (458752) (753664) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_3 t_12
private theorem c_13 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (458752) (753664) (65536) (32768) t_13 = true := combine_splitY2 (by decide) c_3 c_12
private def t_14 : TwoVarTree := .splitY3 t_2 t_13
private theorem c_14 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (458752) (720896) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_2 c_13
private def t_15 : TwoVarTree := .splitX3 t_1 t_14
private theorem c_15 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (393216) (720896) (131072) (65536) t_15 = true := combine_splitX3 (by decide) c_1 c_14
private def t_16 : TwoVarTree := .splitY3 t_0 t_15
private theorem c_16 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (393216) (655360) (131072) (131072) t_16 = true := combine_splitY3 (by decide) c_0 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (393216) (655360) (131072) (131072) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (393216) (655360) (131072) (131072) t_18 = true := combine_splitX2 (by decide) c_16 c_17

def s3_tree_129 : TwoVarTree := t_18
theorem s3_cert_129 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (393216) (655360) (131072) (131072) s3_tree_129 = true := c_18

end DualSmale
