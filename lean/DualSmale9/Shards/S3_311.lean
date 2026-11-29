import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 1) .skip))) .skip) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-262144) (655360) (262144) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨200,-8⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨3,5⟩ ⟨96,40⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,6⟩ ⟨184,24⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨184,48⟩ ⟨0,0⟩ 2)))) .skip) (.splitX2 (.splitY2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_1 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-393216) (851968) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,7⟩ ⟨178,56⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨3,5⟩ ⟨152,2⟩ ⟨0,0⟩ 2) .skip)) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,6⟩ ⟨200,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,6⟩ ⟨176,8⟩ ⟨0,0⟩ 5)) .skip)) .skip)
private theorem c_2 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-458752) (983040) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨192,-8⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨5,6⟩ ⟨176,24⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨180,48⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨3,5⟩ ⟨154,4⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.splitX3 (.leaf ⟨5,6⟩ ⟨176,24⟩ ⟨0,0⟩ 5) (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨204,-16⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip)))) .skip)
private theorem c_3 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-327680) (983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-393216) (983040) (131072) (65536) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-393216) (917504) (131072) (131072) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (851968) (753664) (65536) (32768) (-393216) (917504) (131072) (131072) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (851968) (720896) (65536) (65536) (-393216) (917504) (131072) (131072) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (983040) (720896) (65536) (65536) (-393216) (917504) (131072) (131072) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-393216) (917504) (131072) (131072) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_10 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-131072) (851968) (131072) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,7⟩ ⟨80,40⟩ ⟨0,0⟩ 3) (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨3,3⟩ ⟨144,8⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨3,3⟩ ⟨120,16⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.leaf ⟨5,6⟩ ⟨184,48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) .skip)))) .skip)
private theorem c_11 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-196608) (983040) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨176,24⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨5,6⟩ ⟨176,40⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨176,32⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨5,6⟩ ⟨168,40⟩ ⟨0,0⟩ 5)))) .skip)
private theorem c_12 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-65536) (983040) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-131072) (983040) (131072) (65536) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_10 t_13
private theorem c_14 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-131072) (917504) (131072) (131072) t_14 = true := combine_splitY3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (851968) (753664) (65536) (32768) (-131072) (917504) (131072) (131072) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (851968) (720896) (65536) (65536) (-131072) (917504) (131072) (131072) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (983040) (720896) (65536) (65536) (-131072) (917504) (131072) (131072) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-131072) (917504) (131072) (131072) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_9 t_18
private theorem c_19 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-262144) (917504) (262144) (131072) t_19 = true := combine_splitX3 (by decide) c_9 c_18
private def t_20 : TwoVarTree := .splitY3 t_0 t_19
private theorem c_20 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-262144) (786432) (262144) (262144) t_20 = true := combine_splitY3 (by decide) c_0 c_19

def s3_tree_311 : TwoVarTree := t_20
theorem s3_cert_311 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-262144) (786432) (262144) (262144) s3_tree_311 = true := c_20

end DualSmale
