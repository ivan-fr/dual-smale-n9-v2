import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (851968) (131072) (65536) (327680) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_1 : checkTwoVarTree true (65536) (851968) (65536) (65536) (294912) (753664) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (65536) (851968) (65536) (65536) (360448) (737280) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨-12,-63⟩ ⟨0,0⟩ 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_3 : checkTwoVarTree true (65536) (851968) (65536) (65536) (360448) (770048) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (65536) (851968) (65536) (65536) (360448) (753664) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (65536) (851968) (65536) (65536) (327680) (753664) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_6 : checkTwoVarTree true (196608) (851968) (65536) (65536) (294912) (753664) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_7 : checkTwoVarTree true (196608) (851968) (65536) (65536) (360448) (737280) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 4))))
private theorem c_8 : checkTwoVarTree true (196608) (819200) (65536) (32768) (360448) (770048) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨-11,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-12,-127⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_9 : checkTwoVarTree true (163840) (884736) (32768) (32768) (360448) (770048) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leafQ3 3) (.leaf ⟨4,27⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨2,7⟩ ⟨72,-4⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (229376) (884736) (32768) (32768) (360448) (770048) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (196608) (884736) (65536) (32768) (360448) (770048) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (196608) (851968) (65536) (65536) (360448) (770048) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY3 t_7 t_12
private theorem c_13 : checkTwoVarTree true (196608) (851968) (65536) (65536) (360448) (753664) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (196608) (851968) (65536) (65536) (327680) (753664) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := .splitX2 t_5 t_14
private theorem c_15 : checkTwoVarTree true (131072) (851968) (131072) (65536) (327680) (753664) (65536) (32768) t_15 = true := combine_splitX2 (by decide) c_5 c_14
private def t_16 : TwoVarTree := .splitY3 t_0 t_15
private theorem c_16 : checkTwoVarTree true (131072) (851968) (131072) (65536) (327680) (720896) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_0 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨-39,-122⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨-35,-123⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-1,9⟩ ⟨16,0⟩ ⟨0,0⟩ 4) (.leafQ3 3))))) (.splitY3 .skip (.splitX3 (.leaf ⟨-2,27⟩ ⟨154,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-4,30⟩ ⟨72,-9⟩ ⟨0,0⟩ 4) (.leaf ⟨64,-8⟩ ⟨-61,-180⟩ ⟨0,0⟩ 4)))))
private theorem c_17 : checkTwoVarTree true (32768) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨-28,-125⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨128,0⟩ ⟨-26,-125⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨-10,-63⟩ ⟨0,0⟩ 2)))) (.splitY3 .skip (.splitX3 (.leaf ⟨0,7⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,26⟩ ⟨104,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨1,27⟩ ⟨144,-14⟩ ⟨0,0⟩ 3)))))
private theorem c_18 : checkTwoVarTree true (98304) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (65536) (950272) (65536) (32768) (327680) (720896) (65536) (65536) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,7⟩ ⟨100,-12⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,9⟩ ⟨36,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,28⟩ ⟨142,-8⟩ ⟨0,0⟩ 2)))) (.leaf ⟨-1,14⟩ ⟨118,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,3⟩ ⟨200,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨0,7⟩ ⟨59,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,7⟩ ⟨176,-24⟩ ⟨0,0⟩ 4)))
private theorem c_20 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (327680) (720896) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (65536) (983040) (65536) (65536) (327680) (720896) (65536) (65536) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,6⟩ ⟨88,-4⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨1,25⟩ ⟨104,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨1,26⟩ ⟨142,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,13⟩ ⟨94,0⟩ ⟨0,0⟩ 4)))) (.splitY3 .skip (.splitX3 (.leaf ⟨2,7⟩ ⟨176,-16⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,13⟩ ⟨104,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨1,5⟩ ⟨100,0⟩ ⟨0,0⟩ 2)))))
private theorem c_22 : checkTwoVarTree true (163840) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨3,14⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨2,13⟩ ⟨152,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,7⟩ ⟨80,-4⟩ ⟨0,0⟩ 2)))) (.splitY3 .skip (.leaf ⟨3,7⟩ ⟨176,-24⟩ ⟨0,0⟩ 4)))
private theorem c_23 : checkTwoVarTree true (229376) (950272) (32768) (32768) (327680) (720896) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (196608) (950272) (65536) (32768) (327680) (720896) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨2,5⟩ ⟨176,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨200,-28⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_25 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (327680) (720896) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (196608) (983040) (65536) (65536) (327680) (720896) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (131072) (983040) (131072) (65536) (327680) (720896) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY2 t_16 t_27
private theorem c_28 : checkTwoVarTree true (131072) (917504) (131072) (131072) (327680) (720896) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_16 c_27
private def t_29 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨5,11⟩ ⟨0,0⟩ ⟨36,0⟩ 3) (.leafQ3 4))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 5) (.leafQ3 3)))))))
private theorem c_29 : checkTwoVarTree true (65536) (851968) (65536) (65536) (458752) (688128) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_30 : checkTwoVarTree true (196608) (851968) (65536) (65536) (425984) (688128) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_31 : checkTwoVarTree true (196608) (851968) (65536) (65536) (491520) (671744) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,19⟩ ⟨0,0⟩ ⟨84,0⟩ 3))))
private theorem c_32 : checkTwoVarTree true (196608) (819200) (65536) (32768) (491520) (704512) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_33 : checkTwoVarTree true (163840) (884736) (32768) (32768) (491520) (704512) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,72⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨128,0⟩ ⟨-11,-128⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_34 : checkTwoVarTree true (229376) (884736) (32768) (32768) (491520) (704512) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (196608) (884736) (65536) (32768) (491520) (704512) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (196608) (851968) (65536) (65536) (491520) (704512) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitY3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (196608) (851968) (65536) (65536) (491520) (688128) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .splitX3 t_30 t_37
private theorem c_38 : checkTwoVarTree true (196608) (851968) (65536) (65536) (458752) (688128) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .splitX2 t_29 t_38
private theorem c_39 : checkTwoVarTree true (131072) (851968) (131072) (65536) (458752) (688128) (65536) (32768) t_39 = true := combine_splitX2 (by decide) c_29 c_38
private def t_40 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_40 : checkTwoVarTree true (65536) (950272) (65536) (32768) (425984) (688128) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-4,16⟩ ⟨16,1⟩ ⟨0,0⟩ 7)) (.splitY2 (.splitX2 (.leaf ⟨102,0⟩ ⟨-13,-88⟩ ⟨0,0⟩ 3) (.leaf ⟨128,12⟩ ⟨-1,-135⟩ ⟨0,0⟩ 3)) (.leaf ⟨-18,109⟩ ⟨144,4⟩ ⟨0,0⟩ 5)))
private theorem c_41 : checkTwoVarTree true (65536) (950272) (65536) (32768) (491520) (671744) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨-19,-85⟩ ⟨0,0⟩ 3) (.leaf ⟨112,-12⟩ ⟨-46,-125⟩ ⟨0,0⟩ 7)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_42 : checkTwoVarTree true (32768) (950272) (32768) (32768) (491520) (704512) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨-28,125⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨96,4⟩ ⟨-11,-157⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitY2 (.leafQ3 2) (.leaf ⟨-8,107⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leafQ3 3)))
private theorem c_43 : checkTwoVarTree true (98304) (950272) (32768) (32768) (491520) (704512) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (65536) (950272) (65536) (32768) (491520) (704512) (32768) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_41 t_44
private theorem c_45 : checkTwoVarTree true (65536) (950272) (65536) (32768) (491520) (688128) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitX3 t_40 t_45
private theorem c_46 : checkTwoVarTree true (65536) (950272) (65536) (32768) (458752) (688128) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_40 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-9,63⟩ ⟨136,-2⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-14,41⟩ ⟨56,6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,85⟩ ⟨124,-24⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨-3,29⟩ ⟨104,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨80,-16⟩ ⟨-69,-148⟩ ⟨0,0⟩ 4)))
private theorem c_47 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (458752) (688128) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,44⟩ ⟨142,-8⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨48,-9⟩ ⟨-30,-80⟩ ⟨0,0⟩ 3) (.leaf ⟨-6,61⟩ ⟨126,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,7⟩ ⟨40,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,20⟩ ⟨56,0⟩ ⟨0,0⟩ 4)))
private theorem c_48 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (458752) (688128) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (458752) (688128) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (65536) (983040) (65536) (65536) (458752) (688128) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨5,76⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨-2,107⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,105⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leafQ3 3))))) (.splitX3 (.leaf ⟨1,33⟩ ⟨120,2⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-31,-124⟩ ⟨0,0⟩ 2) (.leaf ⟨80,-16⟩ ⟨-41,-178⟩ ⟨0,0⟩ 4))))
private theorem c_51 : checkTwoVarTree true (163840) (950272) (32768) (32768) (458752) (688128) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨24,0⟩ ⟨17,-112⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨-1,36⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨-11,-128⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨3,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨64,0⟩ ⟨5,-185⟩ ⟨0,0⟩ 3) (.leaf ⟨3,27⟩ ⟨106,0⟩ ⟨0,0⟩ 2))))
private theorem c_52 : checkTwoVarTree true (229376) (950272) (32768) (32768) (458752) (688128) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (196608) (950272) (65536) (32768) (458752) (688128) (65536) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨1,14⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,12⟩ ⟨30,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨2,43⟩ ⟨136,-4⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,14⟩ ⟨76,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7) (.leaf ⟨2,14⟩ ⟨69,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,7⟩ ⟨176,-8⟩ ⟨0,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (458752) (688128) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (196608) (983040) (65536) (65536) (458752) (688128) (65536) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (131072) (983040) (131072) (65536) (458752) (688128) (65536) (32768) t_56 = true := combine_splitX2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitY2 t_39 t_56
private theorem c_57 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (688128) (65536) (32768) t_57 = true := combine_splitY2 (by decide) c_39 c_56
private def t_58 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 4))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 4)) (.splitY3 (.leafQ3 8) (.leafQ3 3)))))
private theorem c_58 : checkTwoVarTree true (65536) (851968) (65536) (65536) (425984) (737280) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4))))
private theorem c_59 : checkTwoVarTree true (65536) (851968) (65536) (65536) (425984) (770048) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (65536) (851968) (65536) (65536) (425984) (753664) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 6)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4))))
private theorem c_61 : checkTwoVarTree true (65536) (851968) (65536) (65536) (491520) (737280) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_62 : checkTwoVarTree true (65536) (851968) (65536) (65536) (491520) (770048) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (65536) (851968) (65536) (65536) (491520) (753664) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (65536) (851968) (65536) (65536) (458752) (753664) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 2))))
private theorem c_65 : checkTwoVarTree true (196608) (819200) (65536) (32768) (425984) (737280) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_66 : checkTwoVarTree true (163840) (884736) (32768) (32768) (425984) (737280) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 2) (.leaf ⟨7,45⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_67 : checkTwoVarTree true (229376) (884736) (32768) (32768) (425984) (737280) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (196608) (884736) (65536) (32768) (425984) (737280) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (196608) (851968) (65536) (65536) (425984) (737280) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_70 : checkTwoVarTree true (196608) (819200) (65536) (32768) (425984) (770048) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_71 : checkTwoVarTree true (163840) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_72 : checkTwoVarTree true (229376) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (196608) (884736) (65536) (32768) (425984) (770048) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (196608) (851968) (65536) (65536) (425984) (770048) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitY3 t_69 t_74
private theorem c_75 : checkTwoVarTree true (196608) (851968) (65536) (65536) (425984) (753664) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨19,39⟩ ⟨0,0⟩ ⟨164,0⟩ 5) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_76 : checkTwoVarTree true (196608) (819200) (65536) (32768) (491520) (737280) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_77 : checkTwoVarTree true (163840) (884736) (32768) (32768) (491520) (737280) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_78 : checkTwoVarTree true (229376) (884736) (32768) (32768) (491520) (737280) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (196608) (884736) (65536) (32768) (491520) (737280) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY2 t_76 t_79
private theorem c_80 : checkTwoVarTree true (196608) (851968) (65536) (65536) (491520) (737280) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 2) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_81 : checkTwoVarTree true (196608) (851968) (65536) (65536) (491520) (770048) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (196608) (851968) (65536) (65536) (491520) (753664) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX3 t_75 t_82
private theorem c_83 : checkTwoVarTree true (196608) (851968) (65536) (65536) (458752) (753664) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_75 c_82
private def t_84 : TwoVarTree := .splitX2 t_64 t_83
private theorem c_84 : checkTwoVarTree true (131072) (851968) (131072) (65536) (458752) (753664) (65536) (32768) t_84 = true := combine_splitX2 (by decide) c_64 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨32,0⟩ ⟨-8,-31⟩ ⟨0,0⟩ 7) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-21,-126⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨-21,103⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leafQ3 2))) (.leaf ⟨128,0⟩ ⟨-20,-127⟩ ⟨0,0⟩ 3)))
private theorem c_85 : checkTwoVarTree true (65536) (950272) (65536) (32768) (425984) (737280) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-31,-124⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,14⟩ ⟨55,-2⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,27⟩ ⟨104,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨0,7⟩ ⟨46,-1⟩ ⟨0,0⟩ 2)))
private theorem c_86 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (425984) (737280) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (65536) (983040) (65536) (65536) (425984) (737280) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_88 : checkTwoVarTree true (65536) (950272) (65536) (32768) (425984) (770048) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-3,23⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leafQ3 3)) (.splitX2 (.leaf ⟨-7,27⟩ ⟨102,2⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,27⟩ ⟨122,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-2,15⟩ ⟨48,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,27⟩ ⟨116,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,27⟩ ⟨128,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,7⟩ ⟨46,0⟩ ⟨0,0⟩ 4)))
private theorem c_89 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (425984) (770048) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (65536) (983040) (65536) (65536) (425984) (770048) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY3 t_87 t_90
private theorem c_91 : checkTwoVarTree true (65536) (983040) (65536) (65536) (425984) (753664) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_92 : checkTwoVarTree true (65536) (950272) (65536) (32768) (491520) (737280) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitY2 (.leafQ3 3) (.leaf ⟨-11,53⟩ ⟨142,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_93 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (491520) (737280) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨-10,49⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,12⟩ ⟨34,-2⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,28⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_94 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (491520) (737280) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (491520) (737280) (32768) (16384) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY2 t_92 t_95
private theorem c_96 : checkTwoVarTree true (65536) (983040) (65536) (65536) (491520) (737280) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_92 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 7) (.leafQ3 3)))
private theorem c_97 : checkTwoVarTree true (65536) (950272) (65536) (32768) (491520) (770048) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_98 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (491520) (770048) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (65536) (983040) (65536) (65536) (491520) (770048) (32768) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_96 t_99
private theorem c_100 : checkTwoVarTree true (65536) (983040) (65536) (65536) (491520) (753664) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitX3 t_91 t_100
private theorem c_101 : checkTwoVarTree true (65536) (983040) (65536) (65536) (458752) (753664) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_91 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-36,-123⟩ ⟨0,0⟩ 2) (.leaf ⟨1,45⟩ ⟨164,-4⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨1,42⟩ ⟨160,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨2,27⟩ ⟨144,-6⟩ ⟨0,0⟩ 2)))
private theorem c_102 : checkTwoVarTree true (163840) (950272) (32768) (32768) (425984) (737280) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.leaf ⟨1,27⟩ ⟨144,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨1,13⟩ ⟨104,-4⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_103 : checkTwoVarTree true (163840) (950272) (32768) (32768) (425984) (770048) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (163840) (950272) (32768) (32768) (425984) (753664) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,13⟩ ⟨69,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,13⟩ ⟨112,8⟩ ⟨0,0⟩ 3) (.leafQ3 2))) (.splitY2 (.leaf ⟨2,13⟩ ⟨82,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨2,13⟩ ⟨104,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨2,13⟩ ⟨94,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨3,13⟩ ⟨176,0⟩ ⟨0,0⟩ 3)))
private theorem c_105 : checkTwoVarTree true (229376) (950272) (32768) (32768) (425984) (753664) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (196608) (950272) (65536) (32768) (425984) (753664) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,9⟩ ⟨48,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨1,14⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,14⟩ ⟨152,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨3,6⟩ ⟨176,-24⟩ ⟨0,0⟩ 4) (.leaf ⟨3,7⟩ ⟨184,-24⟩ ⟨0,0⟩ 2)))
private theorem c_107 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (425984) (753664) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (753664) (32768) (32768) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨-1,46⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leafQ3 2) (.leafQ3 2))) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_109 : checkTwoVarTree true (163840) (950272) (32768) (32768) (491520) (737280) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨6,45⟩ ⟨148,-14⟩ ⟨0,0⟩ 5) (.leaf ⟨5,26⟩ ⟨126,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,27⟩ ⟨154,-6⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨1,13⟩ ⟨44,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨4,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_110 : checkTwoVarTree true (229376) (950272) (32768) (32768) (491520) (737280) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (196608) (950272) (65536) (32768) (491520) (737280) (32768) (16384) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-5,46⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨0,27⟩ ⟨112,8⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,28⟩ ⟨144,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨1,14⟩ ⟨76,2⟩ ⟨0,0⟩ 3) (.leaf ⟨1,7⟩ ⟨53,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,7⟩ ⟨76,0⟩ ⟨0,0⟩ 2)))
private theorem c_112 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (491520) (737280) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (737280) (32768) (16384) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_114 : checkTwoVarTree true (163840) (950272) (32768) (32768) (491520) (770048) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_115 : checkTwoVarTree true (229376) (950272) (32768) (32768) (491520) (770048) (32768) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (196608) (950272) (65536) (32768) (491520) (770048) (32768) (16384) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨0,27⟩ ⟨148,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,7⟩ ⟨48,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_117 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (491520) (770048) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨2,27⟩ ⟨144,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,13⟩ ⟨82,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,13⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,7⟩ ⟨70,0⟩ ⟨0,0⟩ 4))
private theorem c_118 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (491520) (770048) (32768) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (491520) (770048) (32768) (16384) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY2 t_116 t_119
private theorem c_120 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (770048) (32768) (16384) t_120 = true := combine_splitY2 (by decide) c_116 c_119
private def t_121 : TwoVarTree := .splitY3 t_113 t_120
private theorem c_121 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (753664) (32768) (32768) t_121 = true := combine_splitY3 (by decide) c_113 c_120
private def t_122 : TwoVarTree := .splitX3 t_108 t_121
private theorem c_122 : checkTwoVarTree true (196608) (983040) (65536) (65536) (458752) (753664) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_108 c_121
private def t_123 : TwoVarTree := .splitX2 t_101 t_122
private theorem c_123 : checkTwoVarTree true (131072) (983040) (131072) (65536) (458752) (753664) (65536) (32768) t_123 = true := combine_splitX2 (by decide) c_101 c_122
private def t_124 : TwoVarTree := .splitY2 t_84 t_123
private theorem c_124 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (753664) (65536) (32768) t_124 = true := combine_splitY2 (by decide) c_84 c_123
private def t_125 : TwoVarTree := .splitY3 t_57 t_124
private theorem c_125 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (720896) (65536) (65536) t_125 = true := combine_splitY3 (by decide) c_57 c_124
private def t_126 : TwoVarTree := .splitX3 t_28 t_125
private theorem c_126 : checkTwoVarTree true (131072) (917504) (131072) (131072) (393216) (720896) (131072) (65536) t_126 = true := combine_splitX3 (by decide) c_28 c_125

def s3_tree_327 : TwoVarTree := t_126
theorem s3_cert_327 : checkTwoVarTree true (131072) (917504) (131072) (131072) (393216) (720896) (131072) (65536) s3_tree_327 = true := c_126

end DualSmale
