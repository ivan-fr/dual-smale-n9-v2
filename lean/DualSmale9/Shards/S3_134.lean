import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (65536) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-4,13⟩ ⟨200,-48⟩ ⟨0,0⟩ 3) (.leaf ⟨-9,25⟩ ⟨136,-8⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨-4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-4,13⟩ ⟨152,-32⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨-5,6⟩ ⟨136,24⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,3⟩ ⟨21,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,12⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))) (.leaf ⟨-5,6⟩ ⟨148,24⟩ ⟨0,0⟩ 4)))
private theorem c_1 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (65536) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_2 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (65536) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (65536) (819200) (65536) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-3,5⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-3,13⟩ ⟨168,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨-4,5⟩ ⟨136,40⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,1⟩ ⟨148,12⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨-3,7⟩ ⟨200,4⟩ ⟨0,0⟩ 3) (.leaf ⟨-5,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,5⟩ ⟨200,36⟩ ⟨0,0⟩ 3)))
private theorem c_4 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (65536) (819200) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.leaf ⟨-9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-5,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_5 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (65536) (819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (65536) (819200) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (65536) (819200) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (65536) (819200) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_9 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (32768) (868352) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_10 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (32768) (901120) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (32768) (884736) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_12 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (98304) (868352) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX2 (.leafQ3 4) (.leafQ3 5)))
private theorem c_13 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (98304) (901120) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (98304) (884736) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (65536) (884736) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_16 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (32768) (884736) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_17 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (98304) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (65536) (884736) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (65536) (884736) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨208,28⟩ ⟨3,2⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨67,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨7,3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,1⟩ 2)))
private theorem c_20 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (32768) (868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_21 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (32768) (901120) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (32768) (884736) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.leafQ3 4) (.leaf ⟨-4,13⟩ ⟨152,-16⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨-1,3⟩ ⟨36,-4⟩ ⟨0,0⟩ 6) (.leafQ3 2)) (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 6)))
private theorem c_23 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (98304) (868352) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_24 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (98304) (901120) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (98304) (884736) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (65536) (884736) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨3,2⟩ 3) (.leaf ⟨-8,9⟩ ⟨188,46⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨212,24⟩ ⟨3,2⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨1,1⟩ 3) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨208,16⟩ ⟨1,1⟩ 2))) (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨3,2⟩ 4)))
private theorem c_27 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (65536) (884736) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (65536) (884736) (65536) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨5,2⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2)))
private theorem c_29 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (32768) (868352) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_30 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (32768) (901120) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (32768) (884736) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 8) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (98304) (868352) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_33 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (98304) (901120) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (98304) (884736) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (65536) (884736) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨212,12⟩ ⟨1,1⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 3)))
private theorem c_36 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (65536) (884736) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (65536) (884736) (65536) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_28 t_37
private theorem c_38 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (65536) (884736) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_28 c_37
private def t_39 : TwoVarTree := .splitY2 t_19 t_38
private theorem c_39 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (65536) (884736) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_19 c_38
private def t_40 : TwoVarTree := .splitY3 t_8 t_39
private theorem c_40 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (65536) (851968) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_8 c_39
private def t_41 : TwoVarTree := (.splitY3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_41 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (163840) (819200) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 6) (.splitY3 (.leafQ3 3) (.leafQ3 3))) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_42 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (229376) (819200) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (196608) (819200) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_44 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (163840) (819200) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_45 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (229376) (819200) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (196608) (819200) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (196608) (819200) (65536) (32768) t_47 = true := combine_splitX2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨-13,-22⟩ ⟨0,0⟩ 8) (.leaf ⟨-13,26⟩ ⟨132,4⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨-11,26⟩ ⟨82,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨-16,43⟩ ⟨158,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨-4,13⟩ ⟨92,0⟩ ⟨0,0⟩ 6)))
private theorem c_48 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (163840) (819200) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-27,-45⟩ ⟨0,0⟩ 1) (.leaf ⟨-29,67⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-21,43⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-53,-116⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (229376) (819200) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (196608) (819200) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-5,13⟩ ⟨140,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-12,25⟩ ⟨120,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨-5,5⟩ ⟨96,36⟩ ⟨0,0⟩ 3) (.leaf ⟨-4,13⟩ ⟨76,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-4,9⟩ ⟨200,36⟩ ⟨0,0⟩ 4)))
private theorem c_51 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (196608) (819200) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (196608) (819200) (65536) (32768) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨32,0⟩ ⟨-56,-121⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,25⟩ ⟨152,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨-2,13⟩ ⟨156,-16⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨128,0⟩ ⟨-65,-110⟩ ⟨0,0⟩ 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_53 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (196608) (819200) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-2,13⟩ ⟨116,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,13⟩ ⟨164,-32⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨128,0⟩ ⟨-55,-116⟩ ⟨0,0⟩ 2) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitX3 (.leaf ⟨-2,3⟩ ⟨196,84⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-3,12⟩ ⟨80,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,13⟩ ⟨120,0⟩ ⟨0,0⟩ 4))))
private theorem c_54 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (196608) (819200) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (196608) (819200) (65536) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,2⟩ ⟨208,16⟩ ⟨1,1⟩ 3) (.leaf ⟨-3,13⟩ ⟨108,-8⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨3,2⟩ 2) (.leaf ⟨-6,11⟩ ⟨188,56⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨208,24⟩ ⟨1,0⟩ 3)))
private theorem c_56 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (196608) (819200) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (196608) (819200) (65536) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_52 t_57
private theorem c_58 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (196608) (819200) (65536) (32768) t_58 = true := combine_splitX2 (by decide) c_52 c_57
private def t_59 : TwoVarTree := .splitY2 t_47 t_58
private theorem c_59 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (196608) (819200) (65536) (32768) t_59 = true := combine_splitY2 (by decide) c_47 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_60 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (163840) (868352) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_61 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (163840) (901120) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (163840) (884736) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_63 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (229376) (868352) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leafQ3 6) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_64 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (229376) (901120) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (229376) (884736) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (196608) (884736) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_67 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (163840) (884736) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_68 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (229376) (884736) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (196608) (884736) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (196608) (884736) (65536) (32768) t_70 = true := combine_splitX2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitY2 (.leaf ⟨-4,13⟩ ⟨140,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨208,24⟩ ⟨4,3⟩ 2)) (.splitY2 (.leaf ⟨-1,4⟩ ⟨57,-5⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨148,10⟩ ⟨1,1⟩ 2))))
private theorem c_71 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (163840) (868352) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitY2 (.leafQ3 3) (.leaf ⟨-1,3⟩ ⟨64,-5⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))
private theorem c_72 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (163840) (901120) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (163840) (884736) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_74 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (229376) (868352) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitY2 (.leafQ3 8) (.leaf ⟨-5,13⟩ ⟨116,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨-7,12⟩ ⟨100,20⟩ ⟨0,0⟩ 4) (.leafQ3 2)) (.leaf ⟨-2,7⟩ ⟨78,0⟩ ⟨0,0⟩ 4)))
private theorem c_75 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (229376) (868352) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (229376) (868352) (32768) (16384) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_77 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (229376) (901120) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (229376) (884736) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX3 t_73 t_78
private theorem c_79 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (196608) (884736) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_73 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leaf ⟨-9,11⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨212,8⟩ ⟨1,1⟩ 4)))
private theorem c_80 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (163840) (868352) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_81 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (163840) (901120) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-2,10⟩ ⟨194,-24⟩ ⟨2,1⟩ 3) (.leaf ⟨0,1⟩ ⟨35,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨1,1⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,2⟩ ⟨200,28⟩ ⟨3,2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,1⟩ 2)))
private theorem c_82 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (163840) (901120) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (163840) (901120) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (163840) (884736) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_85 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (229376) (868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-3,13⟩ ⟨140,-16⟩ ⟨0,0⟩ 3) (.leafQ3 2)) (.leaf ⟨0,3⟩ ⟨62,-6⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨-8,11⟩ ⟨168,64⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨29,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨208,16⟩ ⟨2,1⟩ 3)))
private theorem c_86 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (229376) (868352) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (229376) (868352) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_88 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (229376) (901120) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (229376) (884736) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX3 t_84 t_89
private theorem c_90 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (196608) (884736) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_84 c_89
private def t_91 : TwoVarTree := .splitX2 t_79 t_90
private theorem c_91 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (196608) (884736) (65536) (32768) t_91 = true := combine_splitX2 (by decide) c_79 c_90
private def t_92 : TwoVarTree := .splitY2 t_70 t_91
private theorem c_92 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (196608) (884736) (65536) (32768) t_92 = true := combine_splitY2 (by decide) c_70 c_91
private def t_93 : TwoVarTree := .splitY3 t_59 t_92
private theorem c_93 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (196608) (851968) (65536) (65536) t_93 = true := combine_splitY3 (by decide) c_59 c_92
private def t_94 : TwoVarTree := .splitX3 t_40 t_93
private theorem c_94 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (131072) (851968) (131072) (65536) t_94 = true := combine_splitX3 (by decide) c_40 c_93

def s3_tree_134 : TwoVarTree := t_94
theorem s3_cert_134 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (131072) (851968) (131072) (65536) s3_tree_134 = true := c_94

end DualSmale
