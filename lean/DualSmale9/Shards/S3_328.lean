import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (327680) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree true (294912) (819200) (32768) (32768) (294912) (753664) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leafQ3 4) (.leaf ⟨9,26⟩ ⟨112,-12⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨9,42⟩ ⟨152,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 4)))))
private theorem c_2 : checkTwoVarTree true (294912) (819200) (32768) (32768) (360448) (753664) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (294912) (819200) (32768) (32768) (327680) (753664) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (294912) (819200) (32768) (32768) (327680) (720896) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨11,41⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨11,41⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨5,-64⟩ ⟨0,0⟩ 3)))))) (.splitY3 .skip (.splitX3 (.leaf ⟨11,42⟩ ⟨128,4⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨11,24⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨6,13⟩ ⟨72,-6⟩ ⟨0,0⟩ 2)))))
private theorem c_5 : checkTwoVarTree true (360448) (819200) (32768) (32768) (327680) (720896) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (327680) (819200) (65536) (32768) (327680) (720896) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨9,27⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨6,25⟩ ⟨176,0⟩ ⟨0,0⟩ 8) (.leaf ⟨5,13⟩ ⟨88,-8⟩ ⟨0,0⟩ 3)))) (.splitY3 .skip (.splitX3 (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨4,13⟩ ⟨112,0⟩ ⟨0,0⟩ 5)))) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨11,27⟩ ⟨152,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨88,0⟩ ⟨0,0⟩ 4))) (.splitY3 .skip (.leaf ⟨5,13⟩ ⟨112,0⟩ ⟨0,0⟩ 3))))
private theorem c_7 : checkTwoVarTree true (327680) (884736) (65536) (32768) (327680) (720896) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (327680) (851968) (65536) (65536) (327680) (720896) (65536) (65536) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨80,0⟩ ⟨54,-155⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨52,-16⟩ ⟨15,-191⟩ ⟨0,0⟩ 2) (.leaf ⟨14,29⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY3 .skip (.splitX3 (.leaf ⟨13,26⟩ ⟨120,-8⟩ ⟨0,0⟩ 1) (.leaf ⟨13,26⟩ ⟨144,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨15,41⟩ ⟨136,16⟩ ⟨0,0⟩ 1) (.leaf ⟨15,25⟩ ⟨112,0⟩ ⟨0,0⟩ 2))) (.splitY3 .skip (.leaf ⟨15,26⟩ ⟨136,0⟩ ⟨0,0⟩ 2))))
private theorem c_9 : checkTwoVarTree true (458752) (819200) (65536) (32768) (327680) (720896) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨6,13⟩ ⟨84,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨6,13⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨5,9⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))
private theorem c_10 : checkTwoVarTree true (458752) (884736) (65536) (32768) (327680) (720896) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (458752) (851968) (65536) (65536) (327680) (720896) (65536) (65536) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (393216) (851968) (131072) (65536) (327680) (720896) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree true (327680) (819200) (65536) (32768) (425984) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_14 : checkTwoVarTree true (327680) (819200) (65536) (32768) (491520) (671744) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.leaf ⟨144,-24⟩ ⟨0,-7⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨3,-56⟩ ⟨0,0⟩ 5) (.leaf ⟨8,15⟩ ⟨0,0⟩ ⟨58,0⟩ 5)))
private theorem c_15 : checkTwoVarTree true (294912) (819200) (32768) (32768) (491520) (704512) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨5,19⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,-16⟩ ⟨15,-183⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨25,84⟩ ⟨144,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,-16⟩ ⟨14,-183⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨28,47⟩ ⟨47,-11⟩ ⟨128,0⟩ 2) (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3))))
private theorem c_16 : checkTwoVarTree true (360448) (819200) (32768) (32768) (491520) (704512) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (327680) (819200) (65536) (32768) (491520) (704512) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY3 t_14 t_17
private theorem c_18 : checkTwoVarTree true (327680) (819200) (65536) (32768) (491520) (688128) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitX3 t_13 t_18
private theorem c_19 : checkTwoVarTree true (327680) (819200) (65536) (32768) (458752) (688128) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨12,53⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨3,13⟩ ⟨52,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨6,41⟩ ⟨168,16⟩ ⟨0,0⟩ 7))))
private theorem c_20 : checkTwoVarTree true (294912) (884736) (32768) (32768) (458752) (688128) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨11,35⟩ ⟨116,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨11,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨12,27⟩ ⟨118,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨11,28⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,28⟩ ⟨134,0⟩ ⟨0,0⟩ 7)))
private theorem c_21 : checkTwoVarTree true (360448) (884736) (32768) (32768) (458752) (688128) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (327680) (884736) (65536) (32768) (458752) (688128) (65536) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (327680) (851968) (65536) (65536) (458752) (688128) (65536) (32768) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨23,58⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨23,44⟩ ⟨136,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨70,0⟩ ⟨74,-171⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨23,54⟩ ⟨152,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 (.leaf ⟨48,0⟩ ⟨43,-85⟩ ⟨0,0⟩ 1) (.leaf ⟨27,44⟩ ⟨126,-8⟩ ⟨0,0⟩ 2)) (.leaf ⟨15,42⟩ ⟨128,16⟩ ⟨0,0⟩ 2)))
private theorem c_24 : checkTwoVarTree true (458752) (819200) (65536) (32768) (458752) (688128) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨13,43⟩ ⟨136,16⟩ ⟨0,0⟩ 1) (.leaf ⟨13,27⟩ ⟨104,-4⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,28⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,9⟩ ⟨36,0⟩ ⟨0,0⟩ 3))
private theorem c_25 : checkTwoVarTree true (458752) (884736) (65536) (32768) (458752) (688128) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (458752) (851968) (65536) (65536) (458752) (688128) (65536) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (393216) (851968) (131072) (65536) (458752) (688128) (65536) (32768) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_28 : checkTwoVarTree true (294912) (819200) (32768) (32768) (425984) (737280) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨12,-127⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨11,26⟩ ⟨136,0⟩ ⟨0,0⟩ 3))))
private theorem c_29 : checkTwoVarTree true (360448) (819200) (32768) (32768) (425984) (737280) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (327680) (819200) (65536) (32768) (425984) (737280) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨10,27⟩ ⟨152,-16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,12⟩ ⟨80,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,13⟩ ⟨92,-4⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨11,27⟩ ⟨152,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,13⟩ ⟨80,0⟩ ⟨0,0⟩ 2)))
private theorem c_31 : checkTwoVarTree true (327680) (884736) (65536) (32768) (425984) (737280) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (327680) (851968) (65536) (65536) (425984) (737280) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_33 : checkTwoVarTree true (294912) (819200) (32768) (32768) (425984) (770048) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨12,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨11,26⟩ ⟨144,-8⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨13,24⟩ ⟨24,-3⟩ ⟨112,-8⟩ 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_34 : checkTwoVarTree true (360448) (819200) (32768) (32768) (409600) (770048) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨14,27⟩ ⟨15,-2⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_35 : checkTwoVarTree true (360448) (819200) (32768) (32768) (442368) (770048) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (360448) (819200) (32768) (32768) (425984) (770048) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (327680) (819200) (65536) (32768) (425984) (770048) (32768) (16384) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨4,29⟩ ⟨176,20⟩ ⟨0,0⟩ 4) (.leafQ3 4)) (.leaf ⟨4,13⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨4,13⟩ ⟨104,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_38 : checkTwoVarTree true (294912) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨5,13⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨5,13⟩ ⟨82,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨94,0⟩ ⟨0,0⟩ 6))) (.leaf ⟨5,13⟩ ⟨104,0⟩ ⟨0,0⟩ 3))
private theorem c_39 : checkTwoVarTree true (360448) (884736) (32768) (32768) (425984) (770048) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (327680) (884736) (65536) (32768) (425984) (770048) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (327680) (851968) (65536) (65536) (425984) (770048) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY3 t_32 t_41
private theorem c_42 : checkTwoVarTree true (327680) (851968) (65536) (65536) (425984) (753664) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_32 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨15,22⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_43 : checkTwoVarTree true (294912) (819200) (32768) (32768) (491520) (737280) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨56,0⟩ ⟨63,-191⟩ ⟨4,-7⟩ 3)) (.splitY2 (.leaf ⟨5,9⟩ ⟨0,0⟩ ⟨44,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_44 : checkTwoVarTree true (360448) (819200) (32768) (32768) (475136) (737280) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨8,11⟩ ⟨0,0⟩ ⟨56,-4⟩ 2) (.leaf ⟨8,11⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_45 : checkTwoVarTree true (360448) (819200) (32768) (32768) (507904) (737280) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (360448) (819200) (32768) (32768) (491520) (737280) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (327680) (819200) (65536) (32768) (491520) (737280) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨7,25⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leafQ3 5)) (.splitX2 (.leaf ⟨5,25⟩ ⟨134,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,12⟩ ⟨78,8⟩ ⟨0,0⟩ 2)))
private theorem c_48 : checkTwoVarTree true (294912) (884736) (32768) (32768) (475136) (737280) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leaf ⟨6,25⟩ ⟨148,12⟩ ⟨0,0⟩ 3))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_49 : checkTwoVarTree true (294912) (884736) (32768) (32768) (507904) (737280) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (294912) (884736) (32768) (32768) (491520) (737280) (32768) (16384) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨11,27⟩ ⟨152,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨11,27⟩ ⟨140,-4⟩ ⟨0,0⟩ 5) (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitX2 (.leaf ⟨5,13⟩ ⟨86,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,13⟩ ⟨84,0⟩ ⟨0,0⟩ 2)))
private theorem c_51 : checkTwoVarTree true (360448) (884736) (32768) (32768) (491520) (737280) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (327680) (884736) (65536) (32768) (491520) (737280) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_47 t_52
private theorem c_53 : checkTwoVarTree true (327680) (851968) (65536) (65536) (491520) (737280) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) .skip))
private theorem c_54 : checkTwoVarTree true (294912) (819200) (32768) (32768) (491520) (770048) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_55 : checkTwoVarTree true (360448) (819200) (32768) (32768) (491520) (770048) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (327680) (819200) (65536) (32768) (491520) (770048) (32768) (16384) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5)) (.splitY3 (.leafQ3 6) (.leafQ3 3)))
private theorem c_57 : checkTwoVarTree true (294912) (884736) (32768) (32768) (491520) (770048) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨5,13⟩ ⟨90,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leaf ⟨5,13⟩ ⟨100,0⟩ ⟨0,0⟩ 3)))
private theorem c_58 : checkTwoVarTree true (360448) (884736) (32768) (32768) (475136) (770048) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨5,13⟩ ⟨92,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_59 : checkTwoVarTree true (360448) (884736) (32768) (32768) (507904) (770048) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (360448) (884736) (32768) (32768) (491520) (770048) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (327680) (884736) (65536) (32768) (491520) (770048) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitY2 t_56 t_61
private theorem c_62 : checkTwoVarTree true (327680) (851968) (65536) (65536) (491520) (770048) (32768) (16384) t_62 = true := combine_splitY2 (by decide) c_56 c_61
private def t_63 : TwoVarTree := .splitY3 t_53 t_62
private theorem c_63 : checkTwoVarTree true (327680) (851968) (65536) (65536) (491520) (753664) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_53 c_62
private def t_64 : TwoVarTree := .splitX3 t_42 t_63
private theorem c_64 : checkTwoVarTree true (327680) (851968) (65536) (65536) (458752) (753664) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_42 c_63
private def t_65 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 2) (.leaf ⟨13,26⟩ ⟨120,-4⟩ ⟨0,0⟩ 2))
private theorem c_65 : checkTwoVarTree true (425984) (819200) (32768) (32768) (425984) (737280) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,25⟩ ⟨112,-8⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.leaf ⟨13,26⟩ ⟨150,0⟩ ⟨0,0⟩ 2))
private theorem c_66 : checkTwoVarTree true (425984) (819200) (32768) (32768) (409600) (770048) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.leaf ⟨13,26⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨13,26⟩ ⟨152,-8⟩ ⟨0,0⟩ 2)))
private theorem c_67 : checkTwoVarTree true (425984) (819200) (32768) (32768) (442368) (770048) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (425984) (819200) (32768) (32768) (425984) (770048) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (425984) (819200) (32768) (32768) (425984) (753664) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,25⟩ ⟨124,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨16,25⟩ ⟨116,-4⟩ ⟨0,0⟩ 1)) (.leaf ⟨15,26⟩ ⟨132,0⟩ ⟨0,0⟩ 2))
private theorem c_70 : checkTwoVarTree true (491520) (819200) (32768) (32768) (425984) (753664) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (458752) (819200) (65536) (32768) (425984) (753664) (32768) (32768) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨6,11⟩ ⟨40,-3⟩ ⟨0,0⟩ 2) (.leaf ⟨15,39⟩ ⟨42,4⟩ ⟨122,20⟩ 2)) (.leaf ⟨13,26⟩ ⟨120,-2⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨28,52⟩ ⟨113,-7⟩ ⟨96,4⟩ 3) (.leaf ⟨13,26⟩ ⟨112,-2⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨16,23⟩ ⟨4,0⟩ ⟨112,-4⟩ 3) (.splitX2 (.leafQ3 3) (.leafQ3 4)))))
private theorem c_72 : checkTwoVarTree true (425984) (819200) (32768) (32768) (491520) (737280) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,25⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.leaf ⟨16,25⟩ ⟨100,-4⟩ ⟨0,0⟩ 1)) (.leaf ⟨15,26⟩ ⟨114,0⟩ ⟨0,0⟩ 2))
private theorem c_73 : checkTwoVarTree true (491520) (819200) (32768) (32768) (491520) (737280) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (458752) (819200) (65536) (32768) (491520) (737280) (32768) (16384) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨15,23⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨13,26⟩ ⟨142,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_75 : checkTwoVarTree true (425984) (819200) (32768) (32768) (475136) (770048) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨16,23⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_76 : checkTwoVarTree true (425984) (819200) (32768) (32768) (507904) (770048) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (425984) (819200) (32768) (32768) (491520) (770048) (32768) (16384) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨15,25⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨15,26⟩ ⟨124,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨15,26⟩ ⟨140,0⟩ ⟨0,0⟩ 1)))
private theorem c_78 : checkTwoVarTree true (491520) (819200) (32768) (32768) (475136) (770048) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.leaf ⟨15,26⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨15,26⟩ ⟨144,0⟩ ⟨0,0⟩ 3)))
private theorem c_79 : checkTwoVarTree true (491520) (819200) (32768) (32768) (507904) (770048) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (491520) (819200) (32768) (32768) (491520) (770048) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX2 t_77 t_80
private theorem c_81 : checkTwoVarTree true (458752) (819200) (65536) (32768) (491520) (770048) (32768) (16384) t_81 = true := combine_splitX2 (by decide) c_77 c_80
private def t_82 : TwoVarTree := .splitY3 t_74 t_81
private theorem c_82 : checkTwoVarTree true (458752) (819200) (65536) (32768) (491520) (753664) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_74 c_81
private def t_83 : TwoVarTree := .splitX3 t_71 t_82
private theorem c_83 : checkTwoVarTree true (458752) (819200) (65536) (32768) (458752) (753664) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_71 c_82
private def t_84 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,13⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,13⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨13,27⟩ ⟨144,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨6,13⟩ ⟨82,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨6,13⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 2))))))
private theorem c_84 : checkTwoVarTree true (425984) (868352) (32768) (16384) (458752) (753664) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 (.leaf ⟨6,13⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨6,13⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,13⟩ ⟨88,0⟩ ⟨0,0⟩ 2)))
private theorem c_85 : checkTwoVarTree true (425984) (901120) (32768) (16384) (458752) (753664) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (425984) (884736) (32768) (32768) (458752) (753664) (65536) (32768) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨7,13⟩ ⟨70,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨7,13⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨74,0⟩ ⟨0,0⟩ 1))) (.splitX3 (.leaf ⟨7,13⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.leaf ⟨7,13⟩ ⟨80,0⟩ ⟨0,0⟩ 2)))
private theorem c_87 : checkTwoVarTree true (491520) (884736) (32768) (32768) (458752) (753664) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (458752) (884736) (65536) (32768) (458752) (753664) (65536) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_83 t_88
private theorem c_89 : checkTwoVarTree true (458752) (851968) (65536) (65536) (458752) (753664) (65536) (32768) t_89 = true := combine_splitY2 (by decide) c_83 c_88
private def t_90 : TwoVarTree := .splitX2 t_64 t_89
private theorem c_90 : checkTwoVarTree true (393216) (851968) (131072) (65536) (458752) (753664) (65536) (32768) t_90 = true := combine_splitX2 (by decide) c_64 c_89
private def t_91 : TwoVarTree := .splitY3 t_27 t_90
private theorem c_91 : checkTwoVarTree true (393216) (851968) (131072) (65536) (458752) (720896) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_27 c_90
private def t_92 : TwoVarTree := .splitX3 t_12 t_91
private theorem c_92 : checkTwoVarTree true (393216) (851968) (131072) (65536) (393216) (720896) (131072) (65536) t_92 = true := combine_splitX3 (by decide) c_12 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨2,7⟩ ⟨80,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,11⟩ ⟨200,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨5,14⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,12⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_93 : checkTwoVarTree true (327680) (950272) (65536) (32768) (327680) (720896) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.leaf ⟨2,7⟩ ⟨40,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨3,42⟩ ⟨162,16⟩ ⟨0,0⟩ 4) (.leaf ⟨7,27⟩ ⟨148,4⟩ ⟨0,0⟩ 3)))
private theorem c_94 : checkTwoVarTree true (294912) (933888) (32768) (16384) (458752) (688128) (65536) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.leaf ⟨3,13⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_95 : checkTwoVarTree true (294912) (933888) (32768) (16384) (425984) (753664) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.leaf ⟨2,13⟩ ⟨65,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,13⟩ ⟨78,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,13⟩ ⟨96,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,13⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_96 : checkTwoVarTree true (294912) (933888) (32768) (16384) (491520) (753664) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (294912) (933888) (32768) (16384) (458752) (753664) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitY3 t_94 t_97
private theorem c_98 : checkTwoVarTree true (294912) (933888) (32768) (16384) (458752) (720896) (65536) (65536) t_98 = true := combine_splitY3 (by decide) c_94 c_97
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,13⟩ ⟨128,8⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨2,7⟩ ⟨96,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,13⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,13⟩ ⟨104,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,13⟩ ⟨98,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,13⟩ ⟨128,16⟩ ⟨0,0⟩ 4))))
private theorem c_99 : checkTwoVarTree true (294912) (966656) (32768) (16384) (458752) (720896) (65536) (65536) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (294912) (950272) (32768) (32768) (458752) (720896) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,14⟩ ⟨80,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨5,14⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,7⟩ ⟨56,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨5,14⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,10⟩ ⟨176,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨3,7⟩ ⟨96,0⟩ ⟨0,0⟩ 4))))
private theorem c_101 : checkTwoVarTree true (360448) (950272) (32768) (32768) (458752) (720896) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (327680) (950272) (65536) (32768) (458752) (720896) (65536) (65536) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitX3 t_93 t_102
private theorem c_103 : checkTwoVarTree true (327680) (950272) (65536) (32768) (393216) (720896) (131072) (65536) t_103 = true := combine_splitX3 (by decide) c_93 c_102
private def t_104 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,7⟩ ⟨200,-28⟩ ⟨0,0⟩ 2) (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨192,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨4,7⟩ ⟨184,-24⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,7⟩ ⟨74,8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))) .skip) (.splitY2 (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip)))
private theorem c_104 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (393216) (720896) (131072) (65536) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (327680) (983040) (65536) (65536) (393216) (720896) (131072) (65536) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,7⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,8⟩ ⟨200,-12⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,7⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨3,7⟩ ⟨80,0⟩ ⟨0,0⟩ 1) (.leaf ⟨3,7⟩ ⟨56,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨7,12⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip))) .skip)
private theorem c_106 : checkTwoVarTree true (458752) (983040) (65536) (65536) (393216) (720896) (131072) (65536) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (393216) (983040) (131072) (65536) (393216) (720896) (131072) (65536) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitY2 t_92 t_107
private theorem c_108 : checkTwoVarTree true (393216) (917504) (131072) (131072) (393216) (720896) (131072) (65536) t_108 = true := combine_splitY2 (by decide) c_92 c_107

def s3_tree_328 : TwoVarTree := t_108
theorem s3_cert_328 : checkTwoVarTree true (393216) (917504) (131072) (131072) (393216) (720896) (131072) (65536) s3_tree_328 = true := c_108

end DualSmale
