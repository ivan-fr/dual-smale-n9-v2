import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-720896) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 6))) (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 3)))))))
private theorem c_1 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-917504) (-720896) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-983040) (-720896) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-753664) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 6))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4))))))
private theorem c_4 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-851968) (-688128) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 6) (.leafQ3 5))) (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) .skip))))
private theorem c_5 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-851968) (-688128) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-688128) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY3 t_3 t_6
private theorem c_7 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-720896) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-917504) (-720896) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitX2 t_1 t_8
private theorem c_9 : checkTwoVarTree false (262144) (917504) (262144) (131072) (-917504) (-720896) (131072) (65536) t_9 = true := combine_splitX2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .splitY2 t_0 t_9
private theorem c_10 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-917504) (-720896) (131072) (65536) t_10 = true := combine_splitY2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leafQ3 3))))))))))
private theorem c_11 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-589824) (131072) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-589824) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-851968) (-622592) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 2)) (.leafQ3 4))))
private theorem c_14 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-884736) (-622592) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4))))
private theorem c_15 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-819200) (-622592) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-851968) (-622592) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leafQ3 4))) (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 3) (.leafQ3 5))))
private theorem c_17 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-851968) (-622592) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-851968) (-622592) (65536) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_13 t_18
private theorem c_19 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-622592) (65536) (32768) t_19 = true := combine_splitY2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨170,-4⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)))))
private theorem c_20 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-851968) (-557056) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 7) (.leafQ3 6)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_21 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-884736) (-557056) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨140,12⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 7))
private theorem c_22 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-819200) (-557056) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-851968) (-557056) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4))))
private theorem c_24 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-884736) (-557056) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 6) (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.leaf ⟨170,26⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5))))
private theorem c_25 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-819200) (-557056) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-851968) (-557056) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-851968) (-557056) (65536) (32768) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY2 t_20 t_27
private theorem c_28 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-557056) (65536) (32768) t_28 = true := combine_splitY2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitY3 t_19 t_28
private theorem c_29 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-589824) (65536) (65536) t_29 = true := combine_splitY3 (by decide) c_19 c_28
private def t_30 : TwoVarTree := .splitX3 t_12 t_29
private theorem c_30 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-917504) (-589824) (131072) (65536) t_30 = true := combine_splitX3 (by decide) c_12 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-983040) (-589824) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 .skip (.leafQ3 8))) (.splitX3 (.splitY3 .skip (.leafQ3 4)) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 7)))))
private theorem c_32 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-851968) (-622592) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 4))) (.splitX3 (.splitY3 .skip (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.splitY2 (.leafQ3 4) .skip))))
private theorem c_33 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-851968) (-622592) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-622592) (65536) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX3 .skip (.splitY3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_35 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-851968) (-557056) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY2 (.leafQ3 5) (.leafQ3 4))))
private theorem c_36 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-851968) (-557056) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-851968) (-557056) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.leafQ3 7))) (.splitY3 (.leafQ3 5) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_38 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-851968) (-557056) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.splitY3 (.leafQ3 8) (.leafQ3 5)))
private theorem c_39 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-851968) (-557056) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-851968) (-557056) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_37 t_40
private theorem c_41 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-557056) (65536) (32768) t_41 = true := combine_splitY2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY3 t_34 t_41
private theorem c_42 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-589824) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_34 c_41
private def t_43 : TwoVarTree := .splitX3 t_31 t_42
private theorem c_43 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-917504) (-589824) (131072) (65536) t_43 = true := combine_splitX3 (by decide) c_31 c_42
private def t_44 : TwoVarTree := .splitX2 t_30 t_43
private theorem c_44 : checkTwoVarTree false (262144) (917504) (262144) (131072) (-917504) (-589824) (131072) (65536) t_44 = true := combine_splitX2 (by decide) c_30 c_43
private def t_45 : TwoVarTree := .splitY2 t_11 t_44
private theorem c_45 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-917504) (-589824) (131072) (65536) t_45 = true := combine_splitY2 (by decide) c_11 c_44
private def t_46 : TwoVarTree := .splitY3 t_10 t_45
private theorem c_46 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-917504) (-655360) (131072) (131072) t_46 = true := combine_splitY3 (by decide) c_10 c_45

def s2_tree_79 : TwoVarTree := t_46
theorem s2_cert_79 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-917504) (-655360) (131072) (131072) s2_tree_79 = true := c_46

end DualSmale
