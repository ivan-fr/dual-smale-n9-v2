import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (294912) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_1 : checkTwoVarTree true (65536) (851968) (65536) (65536) (294912) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (65536) (851968) (65536) (65536) (294912) (819200) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_3 : checkTwoVarTree true (65536) (851968) (65536) (65536) (360448) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_4 : checkTwoVarTree true (65536) (851968) (65536) (65536) (360448) (835584) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (65536) (851968) (65536) (65536) (360448) (819200) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (65536) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_7 : checkTwoVarTree true (196608) (819200) (65536) (32768) (294912) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leaf ⟨1,7⟩ ⟨72,-4⟩ ⟨0,0⟩ 2)) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_8 : checkTwoVarTree true (163840) (884736) (32768) (32768) (294912) (802816) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨3,25⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leafQ3 2)) (.leaf ⟨3,14⟩ ⟨160,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨3,14⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.leafQ3 5)))
private theorem c_9 : checkTwoVarTree true (229376) (884736) (32768) (32768) (294912) (802816) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (196608) (884736) (65536) (32768) (294912) (802816) (32768) (16384) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (196608) (851968) (65536) (65536) (294912) (802816) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_12 : checkTwoVarTree true (196608) (819200) (65536) (32768) (294912) (835584) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 6)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_13 : checkTwoVarTree true (196608) (884736) (65536) (32768) (294912) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (196608) (851968) (65536) (65536) (294912) (835584) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (196608) (851968) (65536) (65536) (294912) (819200) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_16 : checkTwoVarTree true (196608) (819200) (65536) (32768) (360448) (802816) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_17 : checkTwoVarTree true (163840) (884736) (32768) (32768) (360448) (802816) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leaf ⟨3,14⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_18 : checkTwoVarTree true (229376) (884736) (32768) (32768) (360448) (802816) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (196608) (884736) (65536) (32768) (360448) (802816) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (196608) (851968) (65536) (65536) (360448) (802816) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_21 : checkTwoVarTree true (196608) (851968) (65536) (65536) (360448) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (196608) (851968) (65536) (65536) (360448) (819200) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX3 t_15 t_22
private theorem c_23 : checkTwoVarTree true (196608) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_15 c_22
private def t_24 : TwoVarTree := .splitX2 t_6 t_23
private theorem c_24 : checkTwoVarTree true (131072) (851968) (131072) (65536) (327680) (819200) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_6 c_23
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leaf ⟨-2,27⟩ ⟨154,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,13⟩ ⟨118,-2⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,3⟩ ⟨19,-4⟩ ⟨0,0⟩ 7) (.leaf ⟨0,13⟩ ⟨152,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_25 : checkTwoVarTree true (65536) (950272) (65536) (32768) (294912) (802816) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY2 (.leafQ3 2) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_26 : checkTwoVarTree true (65536) (950272) (65536) (32768) (294912) (835584) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (65536) (950272) (65536) (32768) (294912) (819200) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,13⟩ ⟨104,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,12⟩ ⟨154,64⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨212,28⟩ ⟨3,2⟩ 2)))
private theorem c_28 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (294912) (819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (65536) (983040) (65536) (65536) (294912) (819200) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_30 : checkTwoVarTree true (65536) (950272) (65536) (32768) (360448) (802816) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-3,13⟩ ⟨59,1⟩ ⟨0,0⟩ 5) (.leaf ⟨-3,27⟩ ⟨146,-14⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,14⟩ ⟨120,-2⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,13⟩ ⟨100,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨12,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,3⟩ ⟨65,0⟩ ⟨0,0⟩ 2)))
private theorem c_31 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (360448) (802816) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (65536) (983040) (65536) (65536) (360448) (802816) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_33 : checkTwoVarTree true (65536) (950272) (65536) (32768) (360448) (835584) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitY2 (.splitX3 (.leaf ⟨0,7⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leafQ3 2)) (.leaf ⟨0,2⟩ ⟨35,-2⟩ ⟨0,0⟩ 8)))
private theorem c_34 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (360448) (835584) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (65536) (983040) (65536) (65536) (360448) (835584) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_32 t_35
private theorem c_36 : checkTwoVarTree true (65536) (983040) (65536) (65536) (360448) (819200) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitX3 t_29 t_36
private theorem c_37 : checkTwoVarTree true (65536) (983040) (65536) (65536) (327680) (819200) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_29 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,7⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,4⟩ ⟨200,28⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3)))
private theorem c_38 : checkTwoVarTree true (196608) (950272) (65536) (32768) (294912) (819200) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,13⟩ ⟨120,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨1,9⟩ ⟨200,16⟩ ⟨0,0⟩ 3)) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,13⟩ ⟨144,2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨38,6⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨16,3⟩ ⟨0,0⟩ 4) (.leaf ⟨2,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,1⟩ 4)))
private theorem c_39 : checkTwoVarTree true (196608) (950272) (65536) (32768) (360448) (802816) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,0⟩ 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_40 : checkTwoVarTree true (196608) (950272) (65536) (32768) (360448) (835584) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (196608) (950272) (65536) (32768) (360448) (819200) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_38 t_41
private theorem c_42 : checkTwoVarTree true (196608) (950272) (65536) (32768) (327680) (819200) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨212,12⟩ ⟨1,1⟩ 3) (.splitX2 (.leaf ⟨0,4⟩ ⟨59,4⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨-5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨204,16⟩ ⟨1,0⟩ 3)))
private theorem c_43 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (327680) (819200) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (196608) (983040) (65536) (65536) (327680) (819200) (65536) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_37 t_44
private theorem c_45 : checkTwoVarTree true (131072) (983040) (131072) (65536) (327680) (819200) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_37 c_44
private def t_46 : TwoVarTree := .splitY2 t_24 t_45
private theorem c_46 : checkTwoVarTree true (131072) (917504) (131072) (131072) (327680) (819200) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_24 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip))
private theorem c_47 : checkTwoVarTree true (65536) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_48 : checkTwoVarTree true (196608) (851968) (65536) (65536) (294912) (868352) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (196608) (851968) (65536) (65536) (294912) (901120) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (196608) (851968) (65536) (65536) (294912) (884736) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))))
private theorem c_51 : checkTwoVarTree true (196608) (851968) (65536) (65536) (360448) (884736) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (196608) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX2 t_47 t_52
private theorem c_53 : checkTwoVarTree true (131072) (851968) (131072) (65536) (327680) (884736) (65536) (32768) t_53 = true := combine_splitX2 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_54 : checkTwoVarTree true (65536) (950272) (65536) (32768) (294912) (868352) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨-2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨30,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨3,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,28⟩ ⟨3,2⟩ 3)))
private theorem c_55 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (294912) (868352) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (65536) (983040) (65536) (65536) (294912) (868352) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_57 : checkTwoVarTree true (65536) (950272) (65536) (32768) (294912) (901120) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨3,2⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_58 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (294912) (901120) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (65536) (983040) (65536) (65536) (294912) (901120) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (65536) (983040) (65536) (65536) (294912) (884736) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_61 : checkTwoVarTree true (65536) (983040) (65536) (65536) (360448) (868352) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_62 : checkTwoVarTree true (65536) (983040) (65536) (65536) (360448) (901120) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (65536) (983040) (65536) (65536) (360448) (884736) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (65536) (983040) (65536) (65536) (327680) (884736) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_65 : checkTwoVarTree true (196608) (950272) (65536) (32768) (294912) (868352) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨3,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,1⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3))
private theorem c_66 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (294912) (868352) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (196608) (983040) (65536) (65536) (294912) (868352) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_68 : checkTwoVarTree true (196608) (950272) (65536) (32768) (294912) (901120) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 2)))
private theorem c_69 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (294912) (901120) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (196608) (983040) (65536) (65536) (294912) (901120) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (196608) (983040) (65536) (65536) (294912) (884736) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_72 : checkTwoVarTree true (196608) (950272) (65536) (32768) (360448) (868352) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨7,3⟩ 6) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨3,2⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨3,1⟩ 5) (.leaf ⟨0,0⟩ ⟨200,20⟩ ⟨1,1⟩ 2)))
private theorem c_73 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (360448) (868352) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (196608) (983040) (65536) (65536) (360448) (868352) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_75 : checkTwoVarTree true (196608) (983040) (65536) (65536) (360448) (901120) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (196608) (983040) (65536) (65536) (360448) (884736) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX3 t_71 t_76
private theorem c_77 : checkTwoVarTree true (196608) (983040) (65536) (65536) (327680) (884736) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitX2 t_64 t_77
private theorem c_78 : checkTwoVarTree true (131072) (983040) (131072) (65536) (327680) (884736) (65536) (32768) t_78 = true := combine_splitX2 (by decide) c_64 c_77
private def t_79 : TwoVarTree := .splitY2 t_53 t_78
private theorem c_79 : checkTwoVarTree true (131072) (917504) (131072) (131072) (327680) (884736) (65536) (32768) t_79 = true := combine_splitY2 (by decide) c_53 c_78
private def t_80 : TwoVarTree := .splitY3 t_46 t_79
private theorem c_80 : checkTwoVarTree true (131072) (917504) (131072) (131072) (327680) (851968) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_46 c_79

def s3_tree_342 : TwoVarTree := t_80
theorem s3_cert_342 : checkTwoVarTree true (131072) (917504) (131072) (131072) (327680) (851968) (65536) (65536) s3_tree_342 = true := c_80

end DualSmale
