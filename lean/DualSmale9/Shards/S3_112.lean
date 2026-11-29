import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip)) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)) .skip)) .skip)) .skip)) .skip)
private theorem c_0 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-131072) (983040) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 5)))
private theorem c_1 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-196608) (950272) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 .skip (.leafQ3 2))))
private theorem c_2 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-196608) (950272) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-196608) (950272) (65536) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitY3 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3))) .skip)
private theorem c_4 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-196608) (950272) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨-2,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2) (.leaf ⟨-2,0⟩ ⟨200,8⟩ ⟨3,1⟩ 2))) (.splitY2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_5 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-229376) (950272) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨-2,0⟩ ⟨204,24⟩ ⟨1,1⟩ 2) (.leaf ⟨-2,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨3,1⟩ 3) (.leafQ3 2))))
private theorem c_6 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-163840) (950272) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-196608) (950272) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-196608) (950272) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-196608) (950272) (65536) (32768) t_9 = true := combine_splitY2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 .skip (.splitY3 (.leafQ3 4) .skip)))
private theorem c_10 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-196608) (1015808) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 3)))
private theorem c_11 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-196608) (1015808) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_12 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-196608) (1015808) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-196608) (1015808) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-196608) (1015808) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY3 t_9 t_14
private theorem c_15 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-196608) (983040) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_9 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_16 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-98304) (950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_17 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-32768) (950272) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (-65536) (950272) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))))
private theorem c_19 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (-65536) (950272) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-65536) (950272) (65536) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 2)) (.leafQ3 4)) (.splitY3 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4))) .skip)
private theorem c_21 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-65536) (950272) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 6)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨3,2⟩ 4) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,20⟩ ⟨3,1⟩ 5) .skip)))
private theorem c_22 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-98304) (950272) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,5⟩ 4) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨3,2⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_23 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-32768) (950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-65536) (950272) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-65536) (950272) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitY2 t_20 t_25
private theorem c_26 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-65536) (950272) (65536) (32768) t_26 = true := combine_splitY2 (by decide) c_20 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 5) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip)))
private theorem c_27 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (-65536) (1015808) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 5)))
private theorem c_28 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (-65536) (1015808) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 2))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_29 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (-65536) (1015808) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (-65536) (1015808) (65536) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-65536) (1015808) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitY3 t_26 t_31
private theorem c_32 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-65536) (983040) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_26 c_31
private def t_33 : TwoVarTree := .splitX3 t_15 t_32
private theorem c_33 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (-131072) (983040) (131072) (65536) t_33 = true := combine_splitX3 (by decide) c_15 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) .skip)) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 5) .skip)) .skip)))
private theorem c_34 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-196608) (950272) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_35 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-229376) (950272) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨3,1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_36 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-163840) (950272) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-196608) (950272) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_38 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-229376) (933888) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_39 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-229376) (966656) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-229376) (950272) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 8) (.splitY2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2))))
private theorem c_41 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-163840) (933888) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_42 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-163840) (966656) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-163840) (950272) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-196608) (950272) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitX2 t_37 t_44
private theorem c_45 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-196608) (950272) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_37 c_44
private def t_46 : TwoVarTree := .splitY2 t_34 t_45
private theorem c_46 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-196608) (950272) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_34 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-196608) (1015808) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 .skip (.leafQ3 3))))
private theorem c_48 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-196608) (1015808) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))))
private theorem c_49 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-229376) (1015808) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 5)))
private theorem c_50 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-163840) (1015808) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-196608) (1015808) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-196608) (1015808) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY2 t_47 t_52
private theorem c_53 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-196608) (1015808) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_47 c_52
private def t_54 : TwoVarTree := .splitY3 t_46 t_53
private theorem c_54 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-196608) (983040) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_46 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 4))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 5))))
private theorem c_55 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-65536) (950272) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 .skip (.leafQ3 2)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 6))) .skip))
private theorem c_56 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-65536) (950272) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-65536) (950272) (65536) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨3,1⟩ 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_58 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-98304) (950272) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,20⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_59 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-32768) (950272) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-65536) (950272) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3) (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2))))
private theorem c_61 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-98304) (933888) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_62 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-98304) (966656) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-98304) (950272) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 4)))
private theorem c_64 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-32768) (933888) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 6)))
private theorem c_65 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-32768) (966656) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-32768) (950272) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_63 t_66
private theorem c_67 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-65536) (950272) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_63 c_66
private def t_68 : TwoVarTree := .splitX2 t_60 t_67
private theorem c_68 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-65536) (950272) (65536) (32768) t_68 = true := combine_splitX2 (by decide) c_60 c_67
private def t_69 : TwoVarTree := .splitY2 t_57 t_68
private theorem c_69 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-65536) (950272) (65536) (32768) t_69 = true := combine_splitY2 (by decide) c_57 c_68
private def t_70 : TwoVarTree := .skip
private theorem c_70 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-65536) (1015808) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3)))
private theorem c_71 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-98304) (1015808) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_72 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-32768) (1015808) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-65536) (1015808) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 4)))
private theorem c_74 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-98304) (1015808) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_75 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-32768) (1015808) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-65536) (1015808) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-65536) (1015808) (65536) (32768) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitY2 t_70 t_77
private theorem c_78 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-65536) (1015808) (65536) (32768) t_78 = true := combine_splitY2 (by decide) c_70 c_77
private def t_79 : TwoVarTree := .splitY3 t_69 t_78
private theorem c_79 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-65536) (983040) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_69 c_78
private def t_80 : TwoVarTree := .splitX3 t_54 t_79
private theorem c_80 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-131072) (983040) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_54 c_79
private def t_81 : TwoVarTree := .splitX2 t_33 t_80
private theorem c_81 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (-131072) (983040) (131072) (65536) t_81 = true := combine_splitX2 (by decide) c_33 c_80
private def t_82 : TwoVarTree := .splitY2 t_0 t_81
private theorem c_82 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-131072) (983040) (131072) (65536) t_82 = true := combine_splitY2 (by decide) c_0 c_81

def s3_tree_112 : TwoVarTree := t_82
theorem s3_cert_112 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (-131072) (983040) (131072) (65536) s3_tree_112 = true := c_82

end DualSmale
