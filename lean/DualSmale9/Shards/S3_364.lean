import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip))) .skip) .skip))
private theorem c_0 : checkTwoVarTree true (917504) (720896) (131072) (65536) (262144) (655360) (262144) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 1)) .skip))
private theorem c_1 : checkTwoVarTree true (851968) (688128) (65536) (32768) (131072) (851968) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨160,40⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨5,6⟩ ⟨152,32⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨9,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨9,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2) .skip)))) .skip)
private theorem c_2 : checkTwoVarTree true (851968) (688128) (65536) (32768) (65536) (983040) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨152,32⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨72,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,10⟩ ⟨128,0⟩ ⟨12,-9⟩ 4)) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_3 : checkTwoVarTree true (819200) (671744) (32768) (16384) (196608) (983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨9,3⟩ ⟨176,-68⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-9⟩ 5) .skip)))
private theorem c_4 : checkTwoVarTree true (819200) (704512) (32768) (16384) (196608) (983040) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (819200) (688128) (32768) (32768) (196608) (983040) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (884736) (688128) (32768) (32768) (196608) (983040) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (851968) (688128) (65536) (32768) (196608) (983040) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (851968) (688128) (65536) (32768) (131072) (983040) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitY3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (851968) (688128) (65536) (32768) (131072) (917504) (131072) (131072) t_9 = true := combine_splitY3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (851968) (753664) (65536) (32768) (131072) (917504) (131072) (131072) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (851968) (720896) (65536) (65536) (131072) (917504) (131072) (131072) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (983040) (720896) (65536) (65536) (131072) (917504) (131072) (131072) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (917504) (720896) (131072) (65536) (131072) (917504) (131072) (131072) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) .skip)
private theorem c_14 : checkTwoVarTree true (851968) (688128) (65536) (32768) (327680) (851968) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨25,20⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY3 (.leaf ⟨25,20⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨6,5⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_15 : checkTwoVarTree true (819200) (671744) (32768) (16384) (458752) (851968) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))))
private theorem c_16 : checkTwoVarTree true (819200) (704512) (32768) (16384) (458752) (851968) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (819200) (688128) (32768) (32768) (458752) (851968) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (884736) (688128) (32768) (32768) (458752) (851968) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (851968) (688128) (65536) (32768) (458752) (851968) (65536) (65536) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_14 t_19
private theorem c_20 : checkTwoVarTree true (851968) (688128) (65536) (32768) (393216) (851968) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨48,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY2 (.leaf ⟨6,5⟩ ⟨48,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨7,-5⟩ 3)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨27,-15⟩ 4)) .skip) .skip)))
private theorem c_21 : checkTwoVarTree true (819200) (671744) (32768) (16384) (327680) (983040) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_22 : checkTwoVarTree true (819200) (704512) (32768) (16384) (327680) (983040) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (819200) (688128) (32768) (32768) (327680) (983040) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree true (884736) (688128) (32768) (32768) (327680) (983040) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (851968) (688128) (65536) (32768) (327680) (983040) (65536) (65536) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨40,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨119,-47⟩ 4)) .skip) .skip)) (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨12,-5⟩ 3) .skip) .skip))) .skip) .skip)
private theorem c_26 : checkTwoVarTree true (851968) (688128) (65536) (32768) (458752) (983040) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (851968) (688128) (65536) (32768) (393216) (983040) (131072) (65536) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_20 t_27
private theorem c_28 : checkTwoVarTree true (851968) (688128) (65536) (32768) (393216) (917504) (131072) (131072) t_28 = true := combine_splitY3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (851968) (753664) (65536) (32768) (393216) (917504) (131072) (131072) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (851968) (720896) (65536) (65536) (393216) (917504) (131072) (131072) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (983040) (720896) (65536) (65536) (393216) (917504) (131072) (131072) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (917504) (720896) (131072) (65536) (393216) (917504) (131072) (131072) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_13 t_32
private theorem c_33 : checkTwoVarTree true (917504) (720896) (131072) (65536) (262144) (917504) (262144) (131072) t_33 = true := combine_splitX3 (by decide) c_13 c_32
private def t_34 : TwoVarTree := .splitY3 t_0 t_33
private theorem c_34 : checkTwoVarTree true (917504) (720896) (131072) (65536) (262144) (786432) (262144) (262144) t_34 = true := combine_splitY3 (by decide) c_0 c_33

def s3_tree_364 : TwoVarTree := t_34
theorem s3_cert_364 : checkTwoVarTree true (917504) (720896) (131072) (65536) (262144) (786432) (262144) (262144) s3_tree_364 = true := c_34

end DualSmale
