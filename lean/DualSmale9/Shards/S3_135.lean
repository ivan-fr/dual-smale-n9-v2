import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip)) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 5) .skip)) .skip)) .skip)) .skip)) .skip)
private theorem c_0 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (131072) (983040) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_1 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (32768) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.leafQ3 5) (.leafQ3 3)))
private theorem c_2 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (98304) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 4))))
private theorem c_4 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (65536) (950272) (65536) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 4) .skip)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 6) .skip)))
private theorem c_6 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (65536) (950272) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨2,1⟩ 5) .skip) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_7 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (32768) (950272) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_8 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (98304) (950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (65536) (950272) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (65536) (950272) (65536) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitY2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (65536) (950272) (65536) (32768) t_11 = true := combine_splitY2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip)))
private theorem c_12 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (65536) (1015808) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 5)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4)))
private theorem c_13 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (65536) (1015808) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 6)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_14 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (65536) (1015808) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (65536) (1015808) (65536) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (65536) (1015808) (65536) (32768) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitY3 t_11 t_16
private theorem c_17 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (65536) (983040) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 4) (.leafQ3 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_18 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (163840) (950272) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leafQ3 5)))
private theorem c_19 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (229376) (950272) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (196608) (950272) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 6))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 5))))
private theorem c_21 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (196608) (950272) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (196608) (950272) (65536) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_23 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (163840) (950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 2)) .skip))
private theorem c_24 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (229376) (950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (196608) (950272) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_26 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (163840) (950272) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_27 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (229376) (950272) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (196608) (950272) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (196608) (950272) (65536) (32768) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY2 t_22 t_29
private theorem c_30 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (196608) (950272) (65536) (32768) t_30 = true := combine_splitY2 (by decide) c_22 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4))) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip))
private theorem c_31 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (196608) (1015808) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.leafQ3 5)) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_32 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (196608) (1015808) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 2))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_33 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (196608) (1015808) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (196608) (1015808) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (196608) (1015808) (65536) (32768) t_35 = true := combine_splitY2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitY3 t_30 t_35
private theorem c_36 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (196608) (983040) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitX3 t_17 t_36
private theorem c_37 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (131072) (983040) (131072) (65536) t_37 = true := combine_splitX3 (by decide) c_17 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip))))
private theorem c_38 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4))) .skip))
private theorem c_39 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (65536) (950272) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨3,2⟩ 4) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨3,2⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨3,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,20⟩ ⟨1,1⟩ 2))))
private theorem c_41 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (32768) (933888) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_42 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (32768) (966656) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (32768) (950272) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 5) (.splitY2 (.leafQ3 2) (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨3,2⟩ 3))))
private theorem c_44 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (98304) (933888) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_45 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (98304) (966656) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (98304) (950272) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (65536) (950272) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨5,2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2)) (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2))))
private theorem c_48 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (32768) (933888) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (32768) (966656) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (32768) (950272) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨3,1⟩ 3)) (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2))))
private theorem c_51 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (98304) (933888) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_52 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (98304) (966656) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (98304) (950272) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (65536) (950272) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitX2 t_47 t_54
private theorem c_55 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (65536) (950272) (65536) (32768) t_55 = true := combine_splitX2 (by decide) c_47 c_54
private def t_56 : TwoVarTree := .splitY2 t_40 t_55
private theorem c_56 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (65536) (950272) (65536) (32768) t_56 = true := combine_splitY2 (by decide) c_40 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (65536) (1015808) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_58 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (32768) (1015808) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3)))
private theorem c_59 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (98304) (1015808) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (65536) (1015808) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_61 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (32768) (1015808) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_62 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (98304) (1015808) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (65536) (1015808) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (65536) (1015808) (65536) (32768) t_64 = true := combine_splitX2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitY2 t_57 t_64
private theorem c_65 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (65536) (1015808) (65536) (32768) t_65 = true := combine_splitY2 (by decide) c_57 c_64
private def t_66 : TwoVarTree := .splitY3 t_56 t_65
private theorem c_66 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (65536) (983040) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_56 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 3))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 3))) .skip)) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip) .skip))
private theorem c_67 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (196608) (950272) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_68 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (163840) (933888) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2)))
private theorem c_69 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (163840) (966656) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (163840) (950272) (32768) (32768) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_71 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (229376) (950272) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (196608) (950272) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_73 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (163840) (933888) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_74 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (163840) (966656) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (163840) (950272) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_76 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (229376) (933888) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_77 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (229376) (966656) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (229376) (950272) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX3 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (196608) (950272) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX2 t_72 t_79
private theorem c_80 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (196608) (950272) (65536) (32768) t_80 = true := combine_splitX2 (by decide) c_72 c_79
private def t_81 : TwoVarTree := .splitY2 t_67 t_80
private theorem c_81 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (196608) (950272) (65536) (32768) t_81 = true := combine_splitY2 (by decide) c_67 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (196608) (1015808) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 .skip (.leafQ3 3))))
private theorem c_83 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (196608) (1015808) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 4))))
private theorem c_84 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (196608) (1015808) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (196608) (1015808) (65536) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY2 t_82 t_85
private theorem c_86 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (196608) (1015808) (65536) (32768) t_86 = true := combine_splitY2 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitY3 t_81 t_86
private theorem c_87 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (196608) (983040) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_81 c_86
private def t_88 : TwoVarTree := .splitX3 t_66 t_87
private theorem c_88 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (131072) (983040) (131072) (65536) t_88 = true := combine_splitX3 (by decide) c_66 c_87
private def t_89 : TwoVarTree := .splitX2 t_37 t_88
private theorem c_89 : checkTwoVarTree true (-262144) (917504) (262144) (131072) (131072) (983040) (131072) (65536) t_89 = true := combine_splitX2 (by decide) c_37 c_88
private def t_90 : TwoVarTree := .splitY2 t_0 t_89
private theorem c_90 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (131072) (983040) (131072) (65536) t_90 = true := combine_splitY2 (by decide) c_0 c_89

def s3_tree_135 : TwoVarTree := t_90
theorem s3_cert_135 : checkTwoVarTree true (-262144) (786432) (262144) (262144) (131072) (983040) (131072) (65536) s3_tree_135 = true := c_90

end DualSmale
