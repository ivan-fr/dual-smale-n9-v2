import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) (.splitY2 .skip (.leafQ3 6))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_0 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-983040) (-229376) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 4)))))
private theorem c_1 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-1015808) (-229376) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leafQ3 6)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_2 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-950272) (-245760) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 3) (.leafQ3 4))) (.splitX3 (.leafQ3 4) (.leafQ3 4))))
private theorem c_3 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-950272) (-212992) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-950272) (-229376) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-983040) (-229376) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.leafQ3 7) (.splitX2 (.leafQ3 5) (.leafQ3 4)))
private theorem c_6 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-1015808) (-245760) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_7 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-1015808) (-212992) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-1015808) (-229376) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leaf ⟨128,0⟩ ⟨53,-117⟩ ⟨0,0⟩ 4)))
private theorem c_9 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-950272) (-245760) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leaf ⟨128,0⟩ ⟨53,-116⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-950272) (-212992) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-950272) (-229376) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_8 t_11
private theorem c_12 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-983040) (-229376) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitX2 t_5 t_12
private theorem c_13 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-983040) (-229376) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := .splitY2 t_0 t_13
private theorem c_14 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-229376) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 4))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leafQ3 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_15 : checkTwoVarTree false (655360) (589824) (131072) (65536) (-983040) (-163840) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leafQ3 3) (.leafQ3 4))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leafQ3 6) (.splitY2 (.leafQ3 4) (.splitX2 (.splitX3 .skip (.leaf ⟨140,-14⟩ ⟨16,-109⟩ ⟨0,0⟩ 5)) (.leafQ3 4))))))))
private theorem c_16 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-1015808) (-163840) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.splitY2 .skip (.leafQ3 7))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY2 (.leaf ⟨108,-8⟩ ⟨23,-61⟩ ⟨0,0⟩ 3) (.leaf ⟨28,71⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))
private theorem c_17 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-950272) (-180224) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨16,-45⟩ ⟨0,0⟩ 2) (.leaf ⟨26,1⟩ ⟨5,-16⟩ ⟨0,0⟩ 7))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨76,-14⟩ ⟨10,-57⟩ ⟨0,0⟩ 3) (.leaf ⟨56,125⟩ ⟨128,-10⟩ ⟨0,0⟩ 3)))))
private theorem c_18 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-950272) (-147456) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-950272) (-163840) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_16 t_19
private theorem c_20 : checkTwoVarTree false (589824) (720896) (65536) (65536) (-983040) (-163840) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_21 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-1015808) (-180224) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_22 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-1015808) (-147456) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 4) (.leafQ3 5)))) (.splitY2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.leaf ⟨37,62⟩ ⟨128,-20⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_23 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-1015808) (-147456) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-1015808) (-147456) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_21 t_24
private theorem c_25 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-1015808) (-163840) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leaf ⟨36,53⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨32,0⟩ ⟨7,-18⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨59,118⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.leaf ⟨112,14⟩ ⟨81,-113⟩ ⟨0,0⟩ 3))))
private theorem c_26 : checkTwoVarTree false (720896) (688128) (65536) (32768) (-950272) (-163840) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨61,135⟩ ⟨128,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨64,8⟩ ⟨39,-60⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨27,-58⟩ ⟨0,0⟩ 3))
private theorem c_27 : checkTwoVarTree false (720896) (753664) (65536) (32768) (-950272) (-163840) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-950272) (-163840) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_25 t_28
private theorem c_29 : checkTwoVarTree false (720896) (720896) (65536) (65536) (-983040) (-163840) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitX2 t_20 t_29
private theorem c_30 : checkTwoVarTree false (655360) (720896) (131072) (65536) (-983040) (-163840) (65536) (32768) t_30 = true := combine_splitX2 (by decide) c_20 c_29
private def t_31 : TwoVarTree := .splitY2 t_15 t_30
private theorem c_31 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-163840) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_15 c_30
private def t_32 : TwoVarTree := .splitY3 t_14 t_31
private theorem c_32 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-983040) (-196608) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_14 c_31
private def t_33 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))
private theorem c_33 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-851968) (-196608) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (655360) (655360) (131072) (131072) (-917504) (-196608) (131072) (65536) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.leafQ3 8) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 3) (.leafQ3 3))))) .skip)
private theorem c_35 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-983040) (-229376) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 7) (.leafQ3 5))))
private theorem c_36 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-1015808) (-163840) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_37 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-950272) (-163840) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (851968) (589824) (65536) (65536) (-983040) (-163840) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree false (983040) (589824) (65536) (65536) (-983040) (-163840) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-983040) (-163840) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY3 t_35 t_40
private theorem c_41 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-983040) (-196608) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)
private theorem c_42 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-851968) (-196608) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree false (917504) (589824) (131072) (65536) (-917504) (-196608) (131072) (65536) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.splitX2 (.leafQ3 3) .skip)) (.splitY3 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 5) .skip)))
private theorem c_44 : checkTwoVarTree false (851968) (688128) (65536) (32768) (-983040) (-229376) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.leaf ⟨54,63⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_45 : checkTwoVarTree false (851968) (688128) (65536) (32768) (-983040) (-163840) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (851968) (688128) (65536) (32768) (-983040) (-196608) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree false (851968) (753664) (65536) (32768) (-983040) (-196608) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-983040) (-196608) (65536) (65536) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨17,20⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip) .skip)
private theorem c_49 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-851968) (-196608) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (851968) (720896) (65536) (65536) (-917504) (-196608) (131072) (65536) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .skip
private theorem c_51 : checkTwoVarTree false (983040) (720896) (65536) (65536) (-917504) (-196608) (131072) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (917504) (720896) (131072) (65536) (-917504) (-196608) (131072) (65536) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_43 t_52
private theorem c_53 : checkTwoVarTree false (917504) (655360) (131072) (131072) (-917504) (-196608) (131072) (65536) t_53 = true := combine_splitY2 (by decide) c_43 c_52
private def t_54 : TwoVarTree := .splitX2 t_34 t_53
private theorem c_54 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-917504) (-196608) (131072) (65536) t_54 = true := combine_splitX2 (by decide) c_34 c_53

def s2_tree_112 : TwoVarTree := t_54
theorem s2_cert_112 : checkTwoVarTree false (786432) (655360) (262144) (131072) (-917504) (-196608) (131072) (65536) s2_tree_112 = true := c_54

end DualSmale
