import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨9,14⟩ ⟨1,-2⟩ ⟨218,-14⟩ 2) .skip) .skip) .skip)) .skip) .skip) .skip)) .skip) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (655360) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_1 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 7) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_2 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (819200) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3)))
private theorem c_4 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (819200) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (589824) (819200) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)) .skip))
private theorem c_6 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (589824) (819200) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (589824) (819200) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) .skip))
private theorem c_8 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (557056) (819200) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_9 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (622592) (819200) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (589824) (819200) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_11 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (802816) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_12 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (835584) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (819200) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 4) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_14 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (589824) (819200) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_10 t_15
private theorem c_16 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (589824) (819200) (65536) (32768) t_16 = true := combine_splitX2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitY2 t_7 t_16
private theorem c_17 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (819200) (65536) (32768) t_17 = true := combine_splitY2 (by decide) c_7 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leafQ3 6)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip)) .skip)
private theorem c_18 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (589824) (884736) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip)) (.splitY3 (.splitY2 (.leafQ3 4) .skip) .skip))
private theorem c_19 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (589824) (884736) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.leafQ3 2) (.leafQ3 4))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) .skip))
private theorem c_20 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (589824) (884736) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (589824) (884736) (65536) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (884736) (65536) (32768) t_22 = true := combine_splitY2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitY3 t_17 t_22
private theorem c_23 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (851968) (65536) (65536) t_23 = true := combine_splitY3 (by decide) c_17 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 4)) .skip) .skip))) .skip)
private theorem c_24 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (851968) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (655360) (851968) (131072) (65536) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 5) .skip)) .skip) .skip) .skip)
private theorem c_26 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (589824) (819200) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_27 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (557056) (819200) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_28 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (589824) (819200) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_30 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (802816) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_31 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (835584) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (819200) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_33 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (819200) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (589824) (819200) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (589824) (819200) (65536) (32768) t_35 = true := combine_splitX2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitY2 t_26 t_35
private theorem c_36 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (819200) (65536) (32768) t_36 = true := combine_splitY2 (by decide) c_26 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (589824) (884736) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 .skip (.leafQ3 2))) (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip))
private theorem c_38 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (589824) (884736) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip))
private theorem c_39 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (589824) (884736) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (589824) (884736) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (884736) (65536) (32768) t_41 = true := combine_splitY2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY3 t_36 t_41
private theorem c_42 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (851968) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_36 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) .skip) .skip))) .skip)
private theorem c_43 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (851968) (65536) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (655360) (851968) (131072) (65536) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_25 t_44
private theorem c_45 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (655360) (851968) (131072) (65536) t_45 = true := combine_splitX2 (by decide) c_25 c_44
private def t_46 : TwoVarTree := .splitY2 t_0 t_45
private theorem c_46 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (655360) (851968) (131072) (65536) t_46 = true := combine_splitY2 (by decide) c_0 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (655360) (983040) (131072) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (655360) (917504) (131072) (131072) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (917504) (917504) (131072) (131072) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (786432) (917504) (262144) (131072) t_50 = true := combine_splitX3 (by decide) c_48 c_49

def s3_tree_155 : TwoVarTree := t_50
theorem s3_cert_155 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (786432) (917504) (262144) (131072) s3_tree_155 = true := c_50

end DualSmale
