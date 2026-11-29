import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))))) .skip)
private theorem c_0 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (655360) (393216) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (655360) (327680) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (458752) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_3 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (425984) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_4 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (491520) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 1))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.leafQ3 5))))
private theorem c_5 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (753664) (491520) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (720896) (491520) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.leafQ3 4)) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 1))))))
private theorem c_7 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (720896) (491520) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (720896) (491520) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) .skip)))
private theorem c_9 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (720896) (491520) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_10 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (491520) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_11 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (753664) (491520) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (720896) (491520) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (720896) (491520) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (491520) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_3 t_14
private theorem c_15 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (458752) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_3 c_14
private def t_16 : TwoVarTree := .splitX3 t_2 t_15
private theorem c_16 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (655360) (458752) (131072) (65536) t_16 = true := combine_splitX3 (by decide) c_2 c_15
private def t_17 : TwoVarTree := .splitY3 t_1 t_16
private theorem c_17 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (655360) (393216) (131072) (131072) t_17 = true := combine_splitY3 (by decide) c_1 c_16
private def t_18 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_18 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (655360) (327680) (131072) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (458752) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_20 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (425984) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))))
private theorem c_21 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (720896) (491520) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))))
private theorem c_22 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (720896) (491520) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (720896) (491520) (65536) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_24 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (491520) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_25 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (753664) (475136) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_26 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (753664) (507904) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (753664) (491520) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_24 t_27
private theorem c_28 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (720896) (491520) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_24 c_27
private def t_29 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_29 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (491520) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_30 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (475136) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_31 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (507904) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (491520) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_29 t_32
private theorem c_33 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (720896) (491520) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .splitX2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (720896) (491520) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .splitY2 t_23 t_34
private theorem c_35 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (491520) (65536) (32768) t_35 = true := combine_splitY2 (by decide) c_23 c_34
private def t_36 : TwoVarTree := .splitY3 t_20 t_35
private theorem c_36 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (458752) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_20 c_35
private def t_37 : TwoVarTree := .splitX3 t_19 t_36
private theorem c_37 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (655360) (458752) (131072) (65536) t_37 = true := combine_splitX3 (by decide) c_19 c_36
private def t_38 : TwoVarTree := .splitY3 t_18 t_37
private theorem c_38 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (655360) (393216) (131072) (131072) t_38 = true := combine_splitY3 (by decide) c_18 c_37
private def t_39 : TwoVarTree := .splitX2 t_17 t_38
private theorem c_39 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (655360) (393216) (131072) (131072) t_39 = true := combine_splitX2 (by decide) c_17 c_38
private def t_40 : TwoVarTree := .splitY2 t_0 t_39
private theorem c_40 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (655360) (393216) (131072) (131072) t_40 = true := combine_splitY2 (by decide) c_0 c_39

def s3_tree_115 : TwoVarTree := t_40
theorem s3_cert_115 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (655360) (393216) (131072) (131072) s3_tree_115 = true := c_40

end DualSmale
