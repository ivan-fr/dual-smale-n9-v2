import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip) .skip) .skip)) .skip) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (917504) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 2))) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_1 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (851968) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) .skip)
private theorem c_2 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (851968) (557056) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (851968) (557056) (65536) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_4 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (851968) (557056) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_5 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (819200) (557056) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.splitY2 (.leafQ3 2) (.leafQ3 2)))
private theorem c_6 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (884736) (557056) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (851968) (557056) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (851968) (557056) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (851968) (557056) (65536) (32768) t_9 = true := combine_splitY2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) .skip)) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip) .skip))
private theorem c_10 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (851968) (622592) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.leafQ3 3) .skip)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_11 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (851968) (622592) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (851968) (622592) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (851968) (589824) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (983040) (589824) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (917504) (589824) (131072) (65536) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)) .skip) .skip) .skip)
private theorem c_16 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (851968) (557056) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_17 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (819200) (557056) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3)))
private theorem c_18 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (884736) (557056) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (851968) (557056) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 1))) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 1))))
private theorem c_20 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (819200) (540672) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_21 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (819200) (573440) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (819200) (557056) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_23 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (884736) (557056) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (851968) (557056) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (851968) (557056) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY2 t_16 t_25
private theorem c_26 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (851968) (557056) (65536) (32768) t_26 = true := combine_splitY2 (by decide) c_16 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (851968) (622592) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip))
private theorem c_28 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (851968) (622592) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.splitY2 .skip (.leafQ3 6)) .skip))
private theorem c_29 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (851968) (622592) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (851968) (622592) (65536) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (851968) (622592) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitY3 t_26 t_31
private theorem c_32 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (851968) (589824) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_26 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (983040) (589824) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (917504) (589824) (131072) (65536) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_15 t_34
private theorem c_35 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (917504) (589824) (131072) (65536) t_35 = true := combine_splitX2 (by decide) c_15 c_34
private def t_36 : TwoVarTree := .splitY2 t_0 t_35
private theorem c_36 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (917504) (589824) (131072) (65536) t_36 = true := combine_splitY2 (by decide) c_0 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (917504) (720896) (131072) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 6)) .skip) (.splitX3 (.splitY3 (.leafQ3 8) (.leafQ3 3)) .skip))) .skip) .skip)
private theorem c_38 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (917504) (720896) (131072) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.splitY2 .skip (.leafQ3 2))) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) .skip))) .skip) .skip)
private theorem c_39 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (917504) (720896) (131072) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (917504) (720896) (131072) (65536) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (917504) (720896) (131072) (65536) t_41 = true := combine_splitY2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY3 t_36 t_41
private theorem c_42 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (917504) (655360) (131072) (131072) t_42 = true := combine_splitY3 (by decide) c_36 c_41

def s3_tree_154 : TwoVarTree := t_42
theorem s3_cert_154 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (917504) (655360) (131072) (131072) s3_tree_154 = true := c_42

end DualSmale
