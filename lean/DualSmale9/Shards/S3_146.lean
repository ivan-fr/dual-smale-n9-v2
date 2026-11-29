import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4))) (.leafQ3 6)))
private theorem c_0 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (851968) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)) (.leafQ3 3)))
private theorem c_1 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (851968) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (851968) (557056) (65536) (32768) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.splitY2 (.leafQ3 4) (.leafQ3 3))) (.leafQ3 4))) (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 3))))
private theorem c_3 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (851968) (622592) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (851968) (589824) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (983040) (589824) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (917504) (589824) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leafQ3 4)) (.splitY2 (.leafQ3 8) (.leafQ3 3))) (.leafQ3 5)) .skip)
private theorem c_7 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (851968) (557056) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 2)) (.splitY2 (.leafQ3 3) (.leafQ3 2))) (.leafQ3 3))
private theorem c_8 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (851968) (557056) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 6)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_9 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (851968) (557056) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (851968) (557056) (65536) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (851968) (557056) (65536) (32768) t_11 = true := combine_splitY2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) .skip)))
private theorem c_12 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (851968) (622592) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (851968) (589824) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (983040) (589824) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (917504) (589824) (131072) (65536) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_6 t_15
private theorem c_16 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (917504) (589824) (131072) (65536) t_16 = true := combine_splitX2 (by decide) c_6 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (917504) (589824) (131072) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_18 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (851968) (557056) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_19 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (851968) (557056) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (851968) (557056) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (851968) (557056) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (851968) (557056) (65536) (32768) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))) .skip)
private theorem c_23 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (851968) (622592) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (851968) (589824) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (983040) (589824) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (917504) (589824) (131072) (65536) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (917504) (589824) (131072) (65536) t_27 = true := combine_splitX2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitY2 t_16 t_27
private theorem c_28 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (589824) (131072) (65536) t_28 = true := combine_splitY2 (by decide) c_16 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) .skip)) (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) .skip))) .skip) .skip)
private theorem c_29 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (917504) (720896) (131072) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip))) .skip) .skip)
private theorem c_30 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (917504) (720896) (131072) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (917504) (720896) (131072) (65536) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip)) .skip) .skip) .skip))
private theorem c_32 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (917504) (720896) (131072) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (720896) (131072) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_28 t_33
private theorem c_34 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (655360) (131072) (131072) t_34 = true := combine_splitY3 (by decide) c_28 c_33

def s3_tree_146 : TwoVarTree := t_34
theorem s3_cert_146 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (917504) (655360) (131072) (131072) s3_tree_146 = true := c_34

end DualSmale
