import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (-393216) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-458752) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨68,0⟩ ⟨27,-206⟩ ⟨-12,-10⟩ 3)))))) .skip)))) .skip)
private theorem c_2 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-458752) (851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-491520) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,30⟩ ⟨218,-4⟩ ⟨4,-7⟩ 2))))))) .skip)
private theorem c_4 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-491520) (819200) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨218,6⟩ ⟨0,-4⟩ 4)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨5,9⟩ ⟨154,6⟩ ⟨1,-2⟩ 3)) (.leaf ⟨4,13⟩ ⟨218,46⟩ ⟨1,-4⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,13⟩ ⟨152,36⟩ ⟨1,-3⟩ 4))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨1,9⟩ ⟨152,34⟩ ⟨1,-2⟩ 4)) (.leaf ⟨5,11⟩ ⟨214,24⟩ ⟨1,-4⟩ 3)) (.splitY2 (.leaf ⟨6,16⟩ ⟨218,-14⟩ ⟨1,-3⟩ 3) (.leaf ⟨6,13⟩ ⟨218,-6⟩ ⟨1,-3⟩ 2)))))
private theorem c_5 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-491520) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨3,8⟩ ⟨154,36⟩ ⟨1,-3⟩ 2)) .skip))))
private theorem c_6 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-491520) (835584) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-491520) (819200) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-491520) (819200) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-491520) (819200) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨10,41⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))) .skip))
private theorem c_10 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-425984) (819200) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨-1,71⟩ ⟨168,32⟩ ⟨8,-9⟩ 3)))))
private theorem c_11 : checkTwoVarTree true (425984) (737280) (32768) (16384) (-425984) (802816) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨6,80⟩ ⟨216,4⟩ ⟨8,-13⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨-3,34⟩ ⟨218,40⟩ ⟨5,-5⟩ 2)) (.splitX2 (.leaf ⟨5,21⟩ ⟨154,0⟩ ⟨3,-4⟩ 3) (.leaf ⟨5,11⟩ ⟨212,-28⟩ ⟨0,-4⟩ 3))))
private theorem c_12 : checkTwoVarTree true (409600) (770048) (16384) (16384) (-425984) (802816) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨5,48⟩ ⟨218,14⟩ ⟨5,-8⟩ 2)) (.splitX2 (.leaf ⟨-1,40⟩ ⟨214,40⟩ ⟨5,-4⟩ 2) (.leaf ⟨5,14⟩ ⟨212,18⟩ ⟨1,-4⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨5,12⟩ ⟨216,-8⟩ ⟨0,-5⟩ 2) (.leaf ⟨5,14⟩ ⟨212,-14⟩ ⟨1,-3⟩ 3)) (.leaf ⟨12,33⟩ ⟨218,-22⟩ ⟨3,-7⟩ 3)))
private theorem c_13 : checkTwoVarTree true (442368) (770048) (16384) (16384) (-425984) (802816) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-425984) (802816) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-425984) (802816) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,6⟩ ⟨154,-4⟩ ⟨1,-3⟩ 5))))))
private theorem c_16 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-425984) (835584) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-425984) (819200) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨25,-125⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨2,39⟩ ⟨218,40⟩ ⟨4,-5⟩ 2)) (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨10,39⟩ ⟨218,0⟩ ⟨3,-4⟩ 4) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨11,20⟩ ⟨218,-16⟩ ⟨2,-3⟩ 3) (.leaf ⟨3,6⟩ ⟨96,-4⟩ ⟨0,-1⟩ 4))))
private theorem c_18 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-425984) (802816) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨3,14⟩ ⟨154,12⟩ ⟨1,-3⟩ 3) (.leaf ⟨15,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨5,12⟩ ⟨214,32⟩ ⟨1,-4⟩ 2) (.leaf ⟨7,11⟩ ⟨164,-32⟩ ⟨1,-2⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨6,11⟩ ⟨212,-4⟩ ⟨1,-2⟩ 4) (.leaf ⟨4,11⟩ ⟨150,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,14⟩ ⟨156,-10⟩ ⟨1,-3⟩ 2)))
private theorem c_19 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-425984) (802816) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-425984) (802816) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,20⟩ ⟨218,12⟩ ⟨3,-6⟩ 2))) (.splitY2 (.splitX2 .skip (.leaf ⟨8,13⟩ ⟨218,-12⟩ ⟨1,-4⟩ 2)) (.splitX2 (.leaf ⟨3,10⟩ ⟨214,44⟩ ⟨1,-4⟩ 2) (.leaf ⟨3,8⟩ ⟨212,14⟩ ⟨1,-2⟩ 3)))))
private theorem c_21 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-442368) (835584) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨4,15⟩ ⟨216,18⟩ ⟨1,-4⟩ 2)) (.leaf ⟨5,10⟩ ⟨154,-4⟩ ⟨0,-3⟩ 2)))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨3,12⟩ ⟨204,32⟩ ⟨1,-3⟩ 5)) (.leaf ⟨4,23⟩ ⟨218,14⟩ ⟨3,-5⟩ 3)) (.splitY2 (.leaf ⟨6,11⟩ ⟨216,-12⟩ ⟨0,-4⟩ 3) (.leaf ⟨3,8⟩ ⟨188,4⟩ ⟨1,-2⟩ 4))))
private theorem c_22 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-409600) (835584) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-425984) (835584) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-425984) (819200) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX2 t_17 t_24
private theorem c_25 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-425984) (819200) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_17 c_24
private def t_26 : TwoVarTree := .splitY2 t_10 t_25
private theorem c_26 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-425984) (819200) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_10 c_25
private def t_27 : TwoVarTree := .splitX3 t_9 t_26
private theorem c_27 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-458752) (819200) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_9 c_26
private def t_28 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨3,8⟩ ⟨212,40⟩ ⟨1,-3⟩ 4)) .skip)))) .skip))))
private theorem c_28 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-458752) (884736) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-458752) (851968) (65536) (65536) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_2 t_29
private theorem c_30 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-458752) (851968) (65536) (65536) t_30 = true := combine_splitX2 (by decide) c_2 c_29
private def t_31 : TwoVarTree := .splitY2 t_1 t_30
private theorem c_31 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-458752) (851968) (65536) (65536) t_31 = true := combine_splitY2 (by decide) c_1 c_30
private def t_32 : TwoVarTree := .skip
private theorem c_32 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-327680) (851968) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 4)))) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨7,60⟩ ⟨152,-8⟩ ⟨0,0⟩ 6)) (.leaf ⟨3,31⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))))))) .skip)
private theorem c_33 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-327680) (851968) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨13,40⟩ ⟨64,0⟩ ⟨0,0⟩ 7) .skip) (.splitY3 (.leaf ⟨124,-14⟩ ⟨35,-187⟩ ⟨-10,-9⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨48,0⟩ ⟨35,-103⟩ ⟨0,0⟩ 5)))))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨19,-61⟩ ⟨0,0⟩ 4))))))
private theorem c_34 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-327680) (819200) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨14,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨11,46⟩ ⟨218,0⟩ ⟨6,-7⟩ 3)))))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨17,-94⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 4) (.leaf ⟨11,60⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))))
private theorem c_35 : checkTwoVarTree true (425984) (737280) (32768) (16384) (-327680) (819200) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨22,87⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨13,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 (.leaf ⟨5,25⟩ ⟨196,0⟩ ⟨3,-6⟩ 5) (.leaf ⟨1,11⟩ ⟨128,8⟩ ⟨1,-3⟩ 3)))))
private theorem c_36 : checkTwoVarTree true (409600) (770048) (16384) (16384) (-360448) (819200) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨4,31⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨4,16⟩ ⟨218,16⟩ ⟨2,-5⟩ 3)) (.splitX2 (.leaf ⟨2,11⟩ ⟨208,24⟩ ⟨1,-5⟩ 5) (.leaf ⟨5,13⟩ ⟨212,-16⟩ ⟨1,-5⟩ 3))))
private theorem c_37 : checkTwoVarTree true (442368) (761856) (16384) (8192) (-360448) (819200) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨6,19⟩ ⟨64,-10⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨6,9⟩ ⟨206,-6⟩ ⟨2,-5⟩ 4) (.leaf ⟨4,12⟩ ⟨212,-8⟩ ⟨1,-5⟩ 2)) (.splitX2 (.leaf ⟨2,8⟩ ⟨184,8⟩ ⟨1,-4⟩ 3) (.leaf ⟨2,6⟩ ⟨72,-8⟩ ⟨0,-1⟩ 3))))
private theorem c_38 : checkTwoVarTree true (442368) (778240) (16384) (8192) (-360448) (819200) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (442368) (770048) (16384) (16384) (-360448) (819200) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-360448) (819200) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨7,-64⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨3,11⟩ ⟨138,6⟩ ⟨1,-4⟩ 4)) (.leaf ⟨4,15⟩ ⟨32,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨9,39⟩ ⟨144,2⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨7,31⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨9,38⟩ ⟨130,-16⟩ ⟨0,0⟩ 7))))
private theorem c_41 : checkTwoVarTree true (409600) (770048) (16384) (16384) (-294912) (819200) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,27⟩ ⟨92,4⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨9,62⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,37⟩ ⟨132,-16⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨7,22⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,38⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_42 : checkTwoVarTree true (442368) (770048) (16384) (16384) (-294912) (819200) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-294912) (819200) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-327680) (819200) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY2 t_35 t_44
private theorem c_45 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-327680) (819200) (65536) (32768) t_45 = true := combine_splitY2 (by decide) c_35 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨30,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨80,0⟩ ⟨48,-187⟩ ⟨-10,-11⟩ 3)))) (.splitY3 (.leaf ⟨9,30⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,16⟩ ⟨204,12⟩ ⟨1,-3⟩ 3))) (.leaf ⟨6,14⟩ ⟨212,-4⟩ ⟨0,-5⟩ 4))))
private theorem c_46 : checkTwoVarTree true (475136) (737280) (16384) (16384) (-360448) (819200) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,58⟩ ⟨158,16⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨11,24⟩ ⟨218,-14⟩ ⟨2,-5⟩ 5) (.leaf ⟨4,17⟩ ⟨188,36⟩ ⟨1,-4⟩ 3))) (.splitY3 (.leaf ⟨16,37⟩ ⟨142,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨3,14⟩ ⟨212,52⟩ ⟨2,-3⟩ 6) (.leaf ⟨7,11⟩ ⟨192,-32⟩ ⟨0,-3⟩ 3))))
private theorem c_47 : checkTwoVarTree true (507904) (737280) (16384) (16384) (-360448) (819200) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-360448) (819200) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨22,-93⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3) (.leaf ⟨21,58⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨6,19⟩ ⟨72,4⟩ ⟨0,0⟩ 3) (.leaf ⟨19,60⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 3) (.leaf ⟨16,37⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_49 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-294912) (819200) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-327680) (819200) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,19⟩ ⟨68,-4⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨5,14⟩ ⟨214,16⟩ ⟨1,-5⟩ 3) (.splitX2 (.leaf ⟨5,7⟩ ⟨176,-22⟩ ⟨0,-3⟩ 3) (.leaf ⟨7,7⟩ ⟨196,-48⟩ ⟨0,-3⟩ 2)))) (.splitY3 (.leaf ⟨9,14⟩ ⟨214,-24⟩ ⟨1,-4⟩ 2) (.splitX3 (.leaf ⟨3,7⟩ ⟨200,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨5,6⟩ ⟨160,-26⟩ ⟨0,-2⟩ 4))))
private theorem c_51 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-360448) (819200) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨176,-32⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨3,8⟩ ⟨168,12⟩ ⟨1,-2⟩ 4) (.leaf ⟨8,13⟩ ⟨200,-16⟩ ⟨2,-3⟩ 3))) (.leaf ⟨4,7⟩ ⟨154,4⟩ ⟨1,-2⟩ 7))
private theorem c_52 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-360448) (819200) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-360448) (819200) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 8) (.leaf ⟨9,22⟩ ⟨124,-12⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨4,6⟩ ⟨112,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨6,11⟩ ⟨200,6⟩ ⟨0,-1⟩ 3)))
private theorem c_54 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-294912) (819200) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-327680) (819200) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-327680) (819200) (65536) (32768) t_56 = true := combine_splitY2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitX2 t_45 t_56
private theorem c_57 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-327680) (819200) (65536) (32768) t_57 = true := combine_splitX2 (by decide) c_45 c_56
private def t_58 : TwoVarTree := .splitY2 t_34 t_57
private theorem c_58 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-327680) (819200) (65536) (32768) t_58 = true := combine_splitY2 (by decide) c_34 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-360448) (884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-360448) (884736) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨3,8⟩ ⟨154,6⟩ ⟨1,-4⟩ 3)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨53,6⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨3,8⟩ ⟨212,12⟩ ⟨1,-4⟩ 2) (.leaf ⟨3,9⟩ ⟨216,16⟩ ⟨2,-3⟩ 2)))))
private theorem c_61 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-376832) (868352) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,13⟩ ⟨206,24⟩ ⟨2,-3⟩ 4)))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨218,14⟩ ⟨2,-5⟩ 3)) (.splitX2 (.leaf ⟨3,12⟩ ⟨168,16⟩ ⟨3,-4⟩ 4) (.leaf ⟨2,7⟩ ⟨168,32⟩ ⟨2,-3⟩ 3))) (.splitY2 (.leaf ⟨7,11⟩ ⟨218,0⟩ ⟨2,-5⟩ 3) (.leaf ⟨7,13⟩ ⟨218,-40⟩ ⟨2,-4⟩ 5))))
private theorem c_62 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-344064) (868352) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-360448) (868352) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨218,12⟩ ⟨3,-5⟩ 3)) .skip))))
private theorem c_64 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-360448) (901120) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-360448) (884736) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-360448) (884736) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := .splitY2 t_59 t_66
private theorem c_67 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-360448) (884736) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_59 c_66
private def t_68 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,21⟩ ⟨168,-8⟩ ⟨3,-4⟩ 6)))))) .skip))
private theorem c_68 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-294912) (884736) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨128,0⟩ ⟨1,-4⟩ 3)) (.leaf ⟨5,8⟩ ⟨196,-26⟩ ⟨1,-6⟩ 3))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨156,-16⟩ ⟨-1,-5⟩ 3)))) (.splitY2 (.splitX2 .skip (.leaf ⟨7,32⟩ ⟨216,12⟩ ⟨6,-10⟩ 4)) (.splitX2 (.leaf ⟨5,12⟩ ⟨148,-16⟩ ⟨1,-5⟩ 4) (.leaf ⟨5,11⟩ ⟨152,-16⟩ ⟨0,-3⟩ 3)))))) .skip)
private theorem c_69 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-294912) (884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,8⟩ ⟨122,0⟩ ⟨1,-3⟩ 4)))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨6,12⟩ ⟨208,-8⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨7,13⟩ ⟨204,-24⟩ ⟨1,-5⟩ 4) (.leaf ⟨5,8⟩ ⟨148,-8⟩ ⟨1,-3⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨6,13⟩ ⟨212,4⟩ ⟨2,-5⟩ 3) (.leaf ⟨6,8⟩ ⟨176,-16⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨7,11⟩ ⟨172,-32⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨64,-8⟩ ⟨0,-1⟩ 3)))))
private theorem c_70 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-294912) (868352) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨4,13⟩ ⟨182,16⟩ ⟨3,-5⟩ 4) (.leaf ⟨5,11⟩ ⟨140,8⟩ ⟨2,-3⟩ 3)) (.splitX2 (.leaf ⟨5,8⟩ ⟨172,-18⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨116,-42⟩ ⟨-1,-2⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨176,-36⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨52,-10⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨9,13⟩ ⟨180,-40⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨60,-4⟩ ⟨0,-1⟩ 3))))
private theorem c_71 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-294912) (868352) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,8⟩ ⟨176,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨9,13⟩ ⟨218,-32⟩ ⟨2,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨90,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨4,11⟩ ⟨186,0⟩ ⟨1,-2⟩ 3)))
private theorem c_72 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-294912) (868352) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-294912) (868352) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-294912) (868352) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨5,9⟩ ⟨218,6⟩ ⟨3,-6⟩ 3) (.leaf ⟨3,3⟩ ⟨144,-16⟩ ⟨1,-3⟩ 3))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨84,16⟩ ⟨1,-2⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨5,6⟩ ⟨200,-2⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,6⟩ ⟨114,32⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨0,-1⟩ 4))))))
private theorem c_75 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-294912) (901120) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-294912) (884736) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_69 t_76
private theorem c_77 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-294912) (884736) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_69 c_76
private def t_78 : TwoVarTree := .splitY2 t_68 t_77
private theorem c_78 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-294912) (884736) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_68 c_77
private def t_79 : TwoVarTree := .splitX3 t_67 t_78
private theorem c_79 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-327680) (884736) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_67 c_78
private def t_80 : TwoVarTree := .splitY3 t_58 t_79
private theorem c_80 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-327680) (851968) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_58 c_79
private def t_81 : TwoVarTree := .splitX2 t_33 t_80
private theorem c_81 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-327680) (851968) (65536) (65536) t_81 = true := combine_splitX2 (by decide) c_33 c_80
private def t_82 : TwoVarTree := .splitY2 t_32 t_81
private theorem c_82 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-327680) (851968) (65536) (65536) t_82 = true := combine_splitY2 (by decide) c_32 c_81
private def t_83 : TwoVarTree := .splitX3 t_31 t_82
private theorem c_83 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-393216) (851968) (131072) (65536) t_83 = true := combine_splitX3 (by decide) c_31 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-393216) (983040) (131072) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-393216) (917504) (131072) (131072) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX2 t_0 t_85
private theorem c_86 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-393216) (917504) (131072) (131072) t_86 = true := combine_splitX2 (by decide) c_0 c_85

def s3_tree_275 : TwoVarTree := t_86
theorem s3_cert_275 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-393216) (917504) (131072) (131072) s3_tree_275 = true := c_86

end DualSmale
