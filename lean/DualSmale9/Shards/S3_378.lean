import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 4) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)))) .skip))
private theorem c_0 : checkTwoVarTree true (131072) (851968) (131072) (65536) (720896) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_1 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_2 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (704512) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (688128) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_4 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (688128) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (65536) (983040) (65536) (65536) (720896) (688128) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_6 : checkTwoVarTree true (196608) (950272) (65536) (32768) (688128) (671744) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_7 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (688128) (671744) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (671744) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_9 : checkTwoVarTree true (196608) (950272) (65536) (32768) (688128) (704512) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_10 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (688128) (704512) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (704512) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (688128) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_13 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (671744) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_14 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (704512) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (688128) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX3 t_12 t_15
private theorem c_16 : checkTwoVarTree true (196608) (983040) (65536) (65536) (720896) (688128) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitX2 t_5 t_16
private theorem c_17 : checkTwoVarTree true (131072) (983040) (131072) (65536) (720896) (688128) (65536) (32768) t_17 = true := combine_splitX2 (by decide) c_5 c_16
private def t_18 : TwoVarTree := .splitY2 t_0 t_17
private theorem c_18 : checkTwoVarTree true (131072) (917504) (131072) (131072) (720896) (688128) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_0 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (131072) (851968) (131072) (65536) (720896) (753664) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_20 : checkTwoVarTree true (65536) (983040) (65536) (65536) (688128) (753664) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_21 : checkTwoVarTree true (65536) (983040) (65536) (65536) (753664) (753664) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (65536) (983040) (65536) (65536) (720896) (753664) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_23 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (737280) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_24 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (770048) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (196608) (983040) (65536) (65536) (688128) (753664) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 5))))
private theorem c_26 : checkTwoVarTree true (196608) (983040) (65536) (65536) (753664) (753664) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (196608) (983040) (65536) (65536) (720896) (753664) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_22 t_27
private theorem c_28 : checkTwoVarTree true (131072) (983040) (131072) (65536) (720896) (753664) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY2 t_19 t_28
private theorem c_29 : checkTwoVarTree true (131072) (917504) (131072) (131072) (720896) (753664) (65536) (32768) t_29 = true := combine_splitY2 (by decide) c_19 c_28
private def t_30 : TwoVarTree := .splitY3 t_18 t_29
private theorem c_30 : checkTwoVarTree true (131072) (917504) (131072) (131072) (720896) (720896) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_18 c_29

def s3_tree_378 : TwoVarTree := t_30
theorem s3_cert_378 : checkTwoVarTree true (131072) (917504) (131072) (131072) (720896) (720896) (65536) (65536) s3_tree_378 = true := c_30

end DualSmale
