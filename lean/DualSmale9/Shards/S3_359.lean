import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨25,20⟩ ⟨100,0⟩ ⟨28,-15⟩ 3) .skip)))) .skip) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨24,21⟩ ⟨120,0⟩ ⟨28,-13⟩ 2) .skip))) .skip) .skip) (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨9,8⟩ ⟨36,0⟩ ⟨14,-7⟩ 6) .skip) (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨25,22⟩ ⟨112,0⟩ ⟨28,-13⟩ 2) .skip)) (.splitX2 .skip (.leaf ⟨11,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) .skip))))) .skip))
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (458752) (950272) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨10,11⟩ ⟨24,0⟩ ⟨69,-25⟩ 4) .skip) .skip)) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 5) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨3,13⟩ ⟨11,5⟩ ⟨100,14⟩ 4)) (.leafQ3 3))))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip)))) .skip) .skip)
private theorem c_1 : checkTwoVarTree true (589824) (720896) (65536) (65536) (458752) (950272) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨23,22⟩ ⟨120,0⟩ ⟨53,-21⟩ 2) .skip)) (.splitX2 (.splitY3 (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨5,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨23,23⟩ ⟨56,0⟩ ⟨121,-43⟩ 4)) (.splitY3 (.leaf ⟨7,25⟩ ⟨22,12⟩ ⟨112,20⟩ 7) .skip)) .skip)) .skip)))
private theorem c_2 : checkTwoVarTree true (688128) (688128) (32768) (32768) (425984) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨24,23⟩ ⟨128,0⟩ ⟨29,-13⟩ 2) .skip)) (.splitX2 (.splitY3 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨24,21⟩ ⟨118,0⟩ ⟨52,-21⟩ 3)))) .skip)
private theorem c_3 : checkTwoVarTree true (737280) (671744) (16384) (16384) (425984) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨76,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨24,21⟩ ⟨96,0⟩ ⟨52,-23⟩ 4)) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_4 : checkTwoVarTree true (770048) (671744) (16384) (16384) (425984) (933888) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨14,-7⟩ 3)) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitY2 .skip (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_5 : checkTwoVarTree true (770048) (671744) (16384) (16384) (425984) (966656) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (770048) (671744) (16384) (16384) (425984) (950272) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (753664) (671744) (32768) (16384) (425984) (950272) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨23,22⟩ ⟨132,0⟩ ⟨53,-22⟩ 4) (.leaf ⟨11,10⟩ ⟨88,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨11,10⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,29⟩ ⟨108,43⟩ ⟨144,0⟩ 4)) (.splitX3 (.splitY2 (.leaf ⟨25,25⟩ ⟨96,4⟩ ⟨103,-35⟩ 8) (.leaf ⟨9,9⟩ ⟨28,0⟩ ⟨44,-17⟩ 5)) (.splitY2 .skip (.leaf ⟨23,22⟩ ⟨54,0⟩ ⟨144,-53⟩ 5)))))
private theorem c_8 : checkTwoVarTree true (737280) (704512) (16384) (16384) (425984) (933888) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨26,-11⟩ 4))) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨14,34⟩ ⟨92,41⟩ ⟨160,8⟩ 3)) .skip) .skip))
private theorem c_9 : checkTwoVarTree true (737280) (704512) (16384) (16384) (425984) (966656) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (737280) (704512) (16384) (16384) (425984) (950272) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,10⟩ ⟨88,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_11 : checkTwoVarTree true (770048) (704512) (16384) (16384) (425984) (950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (753664) (704512) (32768) (16384) (425984) (950272) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (753664) (688128) (32768) (32768) (425984) (950272) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX2 t_2 t_13
private theorem c_14 : checkTwoVarTree true (720896) (688128) (65536) (32768) (425984) (950272) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_2 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨22,24⟩ ⟨78,0⟩ ⟨121,-41⟩ 5) (.leaf ⟨10,11⟩ ⟨30,0⟩ ⟨61,-20⟩ 4)) (.leaf ⟨10,11⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨10,11⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))
private theorem c_15 : checkTwoVarTree true (688128) (753664) (32768) (32768) (409600) (925696) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨13,33⟩ ⟨85,31⟩ ⟨160,0⟩ 4)) (.splitY3 (.leaf ⟨13,33⟩ ⟨60,21⟩ ⟨172,4⟩ 5) .skip)) (.splitY2 (.leaf ⟨22,23⟩ ⟨116,0⟩ ⟨89,-33⟩ 5) (.leaf ⟨10,11⟩ ⟨104,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨5,12⟩ ⟨41,14⟩ ⟨64,0⟩ 6) (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_16 : checkTwoVarTree true (688128) (753664) (32768) (32768) (409600) (942080) (16384) (8192) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (688128) (753664) (32768) (32768) (409600) (933888) (16384) (16384) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,20⟩ ⟨11,5⟩ ⟨108,20⟩ 3) (.leaf ⟨9,30⟩ ⟨27,14⟩ ⟨168,28⟩ 4)) (.leafQ3 3)) (.splitX3 (.leaf ⟨22,23⟩ ⟨64,0⟩ ⟨121,-41⟩ 3) (.splitY3 (.leafQ3 6) (.leaf ⟨5,12⟩ ⟨15,5⟩ ⟨128,0⟩ 5)))) (.splitX2 (.leafQ3 3) (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_18 : checkTwoVarTree true (688128) (753664) (32768) (32768) (442368) (925696) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨22,23⟩ ⟨74,0⟩ ⟨121,-41⟩ 3) (.leaf ⟨22,23⟩ ⟨50,0⟩ ⟨153,-50⟩ 5)) (.splitY3 (.leaf ⟨7,18⟩ ⟨43,17⟩ ⟨192,8⟩ 4) (.leaf ⟨5,12⟩ ⟨14,5⟩ ⟨112,0⟩ 4)))) (.splitX2 (.leafQ3 4) (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_19 : checkTwoVarTree true (688128) (753664) (32768) (32768) (442368) (942080) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (688128) (753664) (32768) (32768) (442368) (933888) (16384) (16384) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_17 t_20
private theorem c_21 : checkTwoVarTree true (688128) (753664) (32768) (32768) (425984) (933888) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨11,11⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_22 : checkTwoVarTree true (753664) (753664) (32768) (32768) (425984) (933888) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (720896) (753664) (65536) (32768) (425984) (933888) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY2 (.leaf ⟨13,17⟩ ⟨82,8⟩ ⟨74,-20⟩ 6) (.leaf ⟨11,11⟩ ⟨88,0⟩ ⟨89,-33⟩ 4)) (.splitY2 .skip (.leaf ⟨22,23⟩ ⟨72,0⟩ ⟨146,-51⟩ 3)))) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨6,14⟩ ⟨73,23⟩ ⟨184,-4⟩ 5) (.leaf ⟨6,22⟩ ⟨73,32⟩ ⟨192,16⟩ 5)) (.splitY3 (.leaf ⟨4,13⟩ ⟨14,5⟩ ⟨112,8⟩ 5) (.leaf ⟨4,13⟩ ⟨14,5⟩ ⟨136,0⟩ 4))) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_24 : checkTwoVarTree true (688128) (753664) (32768) (32768) (409600) (958464) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨5,16⟩ ⟨37,17⟩ ⟨128,12⟩ 5) .skip) (.leaf ⟨22,23⟩ ⟨96,0⟩ ⟨145,-51⟩ 3)))
private theorem c_25 : checkTwoVarTree true (688128) (753664) (32768) (32768) (409600) (974848) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (688128) (753664) (32768) (32768) (409600) (966656) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨13,33⟩ ⟨50,21⟩ ⟨192,8⟩ 5) .skip)) (.splitX2 (.leafQ3 7) (.splitX3 (.leaf ⟨4,13⟩ ⟨0,0⟩ ⟨128,16⟩ 5) (.leafQ3 3)))) .skip)
private theorem c_27 : checkTwoVarTree true (688128) (753664) (32768) (32768) (442368) (966656) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (688128) (753664) (32768) (32768) (425984) (966656) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨23,22⟩ ⟨128,0⟩ ⟨88,-36⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨30,-11⟩ 4) .skip)) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 3) .skip))
private theorem c_29 : checkTwoVarTree true (753664) (753664) (32768) (32768) (425984) (966656) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (720896) (753664) (65536) (32768) (425984) (966656) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY3 t_23 t_30
private theorem c_31 : checkTwoVarTree true (720896) (753664) (65536) (32768) (425984) (950272) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_23 c_30
private def t_32 : TwoVarTree := .splitY2 t_14 t_31
private theorem c_32 : checkTwoVarTree true (720896) (720896) (65536) (65536) (425984) (950272) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_14 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (688128) (688128) (32768) (32768) (491520) (933888) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨28,23⟩ ⟨66,0⟩ ⟨87,-37⟩ 3)) (.leaf ⟨24,21⟩ ⟨76,0⟩ ⟨119,-47⟩ 5)) (.splitY2 (.leaf ⟨11,26⟩ ⟨46,23⟩ ⟨108,8⟩ 5) (.leaf ⟨11,10⟩ ⟨20,0⟩ ⟨60,-23⟩ 4))) (.splitX3 (.splitY2 .skip (.leaf ⟨24,21⟩ ⟨84,0⟩ ⟨135,-56⟩ 4)) .skip)))
private theorem c_34 : checkTwoVarTree true (753664) (671744) (32768) (16384) (475136) (933888) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨16,45⟩ ⟨59,32⟩ ⟨176,24⟩ 3) (.leaf ⟨14,37⟩ ⟨37,18⟩ ⟨184,16⟩ 6)) (.leaf ⟨9,25⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.leaf ⟨11,10⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,25⟩ ⟨14,6⟩ ⟨120,8⟩ 6) .skip) .skip) (.leaf ⟨24,22⟩ ⟨44,0⟩ ⟨120,-45⟩ 5)))
private theorem c_35 : checkTwoVarTree true (753664) (704512) (32768) (16384) (475136) (933888) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (753664) (688128) (32768) (32768) (475136) (933888) (16384) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨12,46⟩ ⟨12,9⟩ ⟨184,44⟩ 7) .skip)) (.splitX2 (.leaf ⟨7,13⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX3 (.splitY3 (.leaf ⟨11,25⟩ ⟨0,0⟩ ⟨128,12⟩ 3) (.leaf ⟨5,12⟩ ⟨0,0⟩ ⟨128,16⟩ 4)) .skip))) .skip)
private theorem c_37 : checkTwoVarTree true (753664) (688128) (32768) (32768) (507904) (933888) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (753664) (688128) (32768) (32768) (491520) (933888) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (720896) (688128) (65536) (32768) (491520) (933888) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.leafQ3 2)) (.splitY2 (.splitX2 .skip (.leaf ⟨7,14⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leafQ3 3))) (.leafQ3 5))
private theorem c_40 : checkTwoVarTree true (688128) (753664) (32768) (32768) (491520) (933888) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨11,11⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)) (.leafQ3 8)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨7,14⟩ ⟨13,5⟩ ⟨128,0⟩ 4) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-5⟩ 2)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨15,-5⟩ 4))) (.splitY3 (.leafQ3 7) .skip))
private theorem c_41 : checkTwoVarTree true (753664) (753664) (32768) (32768) (491520) (933888) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (720896) (753664) (65536) (32768) (491520) (933888) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (720896) (720896) (65536) (65536) (491520) (933888) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (720896) (720896) (65536) (65536) (491520) (966656) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (720896) (720896) (65536) (65536) (491520) (950272) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX3 t_32 t_45
private theorem c_46 : checkTwoVarTree true (720896) (720896) (65536) (65536) (458752) (950272) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_32 c_45
private def t_47 : TwoVarTree := .splitX2 t_1 t_46
private theorem c_47 : checkTwoVarTree true (655360) (720896) (131072) (65536) (458752) (950272) (65536) (32768) t_47 = true := combine_splitX2 (by decide) c_1 c_46
private def t_48 : TwoVarTree := .splitY2 t_0 t_47
private theorem c_48 : checkTwoVarTree true (655360) (655360) (131072) (131072) (458752) (950272) (65536) (32768) t_48 = true := combine_splitY2 (by decide) c_0 c_47
private def t_49 : TwoVarTree := .skip
private theorem c_49 : checkTwoVarTree true (655360) (655360) (131072) (131072) (458752) (1015808) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (655360) (655360) (131072) (131072) (458752) (983040) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_48 c_49

def s3_tree_359 : TwoVarTree := t_50
theorem s3_cert_359 : checkTwoVarTree true (655360) (655360) (131072) (131072) (458752) (983040) (65536) (65536) s3_tree_359 = true := c_50

end DualSmale
