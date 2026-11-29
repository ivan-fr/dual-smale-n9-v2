import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨-13,-24⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨-26,-49⟩ ⟨0,0⟩ 8) (.leafQ3 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_0 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (294912) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_1 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (294912) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (294912) (819200) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨7,55⟩ ⟨0,0⟩ ⟨160,0⟩ 3) (.leafQ3 5)) (.splitY3 (.leaf ⟨11,39⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 4))) .skip)
private theorem c_3 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (360448) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_4 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (360448) (802816) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (360448) (802816) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_6 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (360448) (835584) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (360448) (819200) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_9 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (294912) (802816) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_10 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (294912) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (294912) (819200) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 5)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4))))
private theorem c_12 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (360448) (802816) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_13 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (360448) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (360448) (819200) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX2 t_8 t_15
private theorem c_16 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (327680) (819200) (65536) (32768) t_16 = true := combine_splitX2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leaf ⟨64,0⟩ ⟨-12,-63⟩ ⟨0,0⟩ 2) (.leaf ⟨-29,68⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_17 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (294912) (802816) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-25,44⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,13⟩ ⟨70,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨-12,41⟩ ⟨134,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-4,13⟩ ⟨80,0⟩ ⟨0,0⟩ 3)))
private theorem c_18 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (294912) (802816) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (294912) (802816) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_20 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (294912) (835584) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-11,16⟩ ⟨56,4⟩ ⟨0,0⟩ 5) (.leafQ3 2)) (.leaf ⟨-15,26⟩ ⟨124,4⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨-10,25⟩ ⟨96,-6⟩ ⟨0,0⟩ 5) (.leafQ3 2)) (.leaf ⟨-4,13⟩ ⟨76,-2⟩ ⟨0,0⟩ 7)))
private theorem c_21 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (294912) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (294912) (835584) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (294912) (819200) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_24 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (360448) (802816) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_25 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (360448) (835584) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (360448) (819200) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (327680) (819200) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY2 (.leafQ3 2) (.leaf ⟨-5,26⟩ ⟨124,-8⟩ ⟨0,0⟩ 3)) (.leafQ3 4)))
private theorem c_28 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (294912) (802816) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-6,27⟩ ⟨118,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,7⟩ ⟨63,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-3,13⟩ ⟨90,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨15,-2⟩ ⟨0,0⟩ 2)))
private theorem c_29 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (294912) (802816) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (294912) (802816) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_31 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (294912) (835584) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-3,13⟩ ⟨72,0⟩ ⟨0,0⟩ 5) (.leafQ3 2)) (.leaf ⟨-3,13⟩ ⟨98,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨-5,26⟩ ⟨140,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-2,13⟩ ⟨98,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨-8,11⟩ ⟨144,68⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (294912) (835584) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (294912) (835584) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (294912) (819200) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_35 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (360448) (802816) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.splitX3 (.leaf ⟨-5,26⟩ ⟨98,-8⟩ ⟨0,0⟩ 5) (.leafQ3 2)) (.leaf ⟨-5,27⟩ ⟨140,-8⟩ ⟨0,0⟩ 6)))
private theorem c_36 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (360448) (802816) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (360448) (802816) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_38 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (360448) (835584) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (360448) (819200) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_34 t_39
private theorem c_40 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (327680) (819200) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_34 c_39
private def t_41 : TwoVarTree := .splitX2 t_27 t_40
private theorem c_41 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (327680) (819200) (65536) (32768) t_41 = true := combine_splitX2 (by decide) c_27 c_40
private def t_42 : TwoVarTree := .splitY2 t_16 t_41
private theorem c_42 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (327680) (819200) (65536) (32768) t_42 = true := combine_splitY2 (by decide) c_16 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leafQ3 5))))
private theorem c_43 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (294912) (884736) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)))
private theorem c_44 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (360448) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 6) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip))) .skip))
private theorem c_46 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (327680) (884736) (65536) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_48 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (294912) (868352) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (294912) (901120) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (294912) (884736) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_51 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (360448) (868352) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_52 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (360448) (901120) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (360448) (884736) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (327680) (884736) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_55 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (294912) (868352) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_56 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (294912) (901120) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (294912) (884736) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_58 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (360448) (868352) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_59 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (360448) (901120) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (360448) (884736) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_57 t_60
private theorem c_61 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (327680) (884736) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitX2 t_54 t_61
private theorem c_62 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (327680) (884736) (65536) (32768) t_62 = true := combine_splitX2 (by decide) c_54 c_61
private def t_63 : TwoVarTree := .splitY2 t_47 t_62
private theorem c_63 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (327680) (884736) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_47 c_62
private def t_64 : TwoVarTree := .splitY3 t_42 t_63
private theorem c_64 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (327680) (851968) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_42 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨9,40⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_65 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (425984) (802816) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_66 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (425984) (835584) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (425984) (819200) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)))
private theorem c_68 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (491520) (819200) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (458752) (819200) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip))))
private theorem c_70 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (425984) (819200) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))) .skip)
private theorem c_71 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (491520) (819200) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (458752) (819200) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (458752) (819200) (65536) (32768) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_74 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (425984) (802816) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 6) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_75 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (425984) (835584) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (425984) (819200) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_77 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (491520) (802816) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_78 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (491520) (835584) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (491520) (819200) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX3 t_76 t_79
private theorem c_80 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (458752) (819200) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_76 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_81 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (425984) (802816) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_82 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (425984) (835584) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (425984) (819200) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_84 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (491520) (802816) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_85 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (491520) (835584) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (491520) (819200) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitX3 t_83 t_86
private theorem c_87 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (458752) (819200) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_83 c_86
private def t_88 : TwoVarTree := .splitX2 t_80 t_87
private theorem c_88 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (458752) (819200) (65536) (32768) t_88 = true := combine_splitX2 (by decide) c_80 c_87
private def t_89 : TwoVarTree := .splitY2 t_73 t_88
private theorem c_89 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (458752) (819200) (65536) (32768) t_89 = true := combine_splitY2 (by decide) c_73 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leafQ3 4))) .skip) .skip) .skip)
private theorem c_90 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (458752) (884736) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_91 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (425984) (884736) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_92 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (491520) (884736) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (458752) (884736) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_94 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (425984) (868352) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_95 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (425984) (901120) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (425984) (884736) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_97 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (491520) (884736) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (458752) (884736) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX2 t_93 t_98
private theorem c_99 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (458752) (884736) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_93 c_98
private def t_100 : TwoVarTree := .splitY2 t_90 t_99
private theorem c_100 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (458752) (884736) (65536) (32768) t_100 = true := combine_splitY2 (by decide) c_90 c_99
private def t_101 : TwoVarTree := .splitY3 t_89 t_100
private theorem c_101 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (458752) (851968) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_89 c_100
private def t_102 : TwoVarTree := .splitX3 t_64 t_101
private theorem c_102 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (393216) (851968) (131072) (65536) t_102 = true := combine_splitX3 (by decide) c_64 c_101

def s3_tree_139 : TwoVarTree := t_102
theorem s3_cert_139 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (393216) (851968) (131072) (65536) s3_tree_139 = true := c_102

end DualSmale
