import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (-131072) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-196608) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,38⟩ ⟨136,0⟩ ⟨0,0⟩ 4))))))) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨3,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨7,39⟩ ⟨168,0⟩ ⟨0,0⟩ 4)))))) .skip)))))
private theorem c_2 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-196608) (851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_3 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-196608) (819200) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_4 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-196608) (819200) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 2) (.leaf ⟨17,38⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 2) (.leaf ⟨6,11⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨17,-62⟩ ⟨0,0⟩ 2)))
private theorem c_5 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-196608) (819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-196608) (819200) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-196608) (819200) (65536) (32768) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨80,0⟩ ⟨60,-170⟩ ⟨-8,-13⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨152,-16⟩ ⟨0,-3⟩ 5)) (.leaf ⟨18,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) .skip))
private theorem c_8 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-229376) (884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨13,58⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨7,30⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))))
private theorem c_9 : checkTwoVarTree true (425984) (737280) (32768) (16384) (-229376) (868352) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨126,0⟩ ⟨1,-7⟩ 4)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,8⟩ ⟨160,-12⟩ ⟨-1,-6⟩ 4)) (.splitY2 (.leaf ⟨5,11⟩ ⟨148,0⟩ ⟨1,-6⟩ 4) (.leaf ⟨5,12⟩ ⟨162,0⟩ ⟨1,-6⟩ 3))) (.splitX2 (.leaf ⟨4,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨142,-16⟩ ⟨-1,-4⟩ 4))))
private theorem c_10 : checkTwoVarTree true (409600) (770048) (16384) (16384) (-229376) (868352) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,13⟩ ⟨162,-2⟩ ⟨1,-6⟩ 3)) (.leaf ⟨7,11⟩ ⟨152,-32⟩ ⟨0,-5⟩ 4)) (.splitX2 (.leaf ⟨13,37⟩ ⟨130,-22⟩ ⟨0,0⟩ 5) (.leaf ⟨5,11⟩ ⟨158,0⟩ ⟨0,-4⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨6,19⟩ ⟨80,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨8,13⟩ ⟨180,-32⟩ ⟨0,-4⟩ 3)) (.splitX2 (.leaf ⟨7,14⟩ ⟨150,-32⟩ ⟨0,-5⟩ 3) (.leaf ⟨5,11⟩ ⟨170,-16⟩ ⟨0,-4⟩ 2))))
private theorem c_11 : checkTwoVarTree true (442368) (770048) (16384) (16384) (-229376) (868352) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-229376) (868352) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-229376) (868352) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,13⟩ ⟨178,-24⟩ ⟨0,-5⟩ 4)))))))
private theorem c_14 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-229376) (901120) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-229376) (884736) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨11,65⟩ ⟨212,16⟩ ⟨10,-12⟩ 4)) (.splitX2 (.leaf ⟨20,57⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,11⟩ ⟨156,-6⟩ ⟨1,-5⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨9,59⟩ ⟨192,16⟩ ⟨10,-12⟩ 5) (.leaf ⟨7,11⟩ ⟨144,-16⟩ ⟨1,-4⟩ 3)) (.splitX2 (.leaf ⟨9,11⟩ ⟨178,-48⟩ ⟨-1,-5⟩ 4) (.leaf ⟨7,11⟩ ⟨144,-16⟩ ⟨1,-5⟩ 3))))
private theorem c_16 : checkTwoVarTree true (475136) (737280) (16384) (16384) (-229376) (868352) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨10,9⟩ ⟨142,-54⟩ ⟨-1,-4⟩ 4) (.leaf ⟨17,36⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨16,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,9⟩ ⟨176,-32⟩ ⟨0,-3⟩ 4)))
private theorem c_17 : checkTwoVarTree true (507904) (737280) (16384) (16384) (-229376) (868352) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-229376) (868352) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,8⟩ ⟨176,-2⟩ ⟨1,-4⟩ 5)))) (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,-5⟩ 7)) (.leaf ⟨9,20⟩ ⟨176,-24⟩ ⟨1,-3⟩ 6)))))
private theorem c_19 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-229376) (901120) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-229376) (884736) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨11,38⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨7,11⟩ ⟨176,-34⟩ ⟨-1,-3⟩ 3) (.leaf ⟨7,22⟩ ⟨134,-4⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨3,5⟩ ⟨132,-12⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨104,-32⟩ ⟨-1,-3⟩ 3)))))
private theorem c_21 : checkTwoVarTree true (475136) (761856) (16384) (8192) (-229376) (884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨5,11⟩ ⟨88,-12⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,6⟩ ⟨140,-24⟩ ⟨0,-4⟩ 3)) (.splitY2 (.leaf ⟨4,7⟩ ⟨172,6⟩ ⟨2,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨100,-34⟩ ⟨-1,-2⟩ 3))) (.splitX2 (.leaf ⟨5,6⟩ ⟨152,-16⟩ ⟨0,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨144,-20⟩ ⟨-1,-3⟩ 4))))
private theorem c_22 : checkTwoVarTree true (475136) (778240) (16384) (8192) (-229376) (884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-229376) (884736) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.leaf ⟨9,22⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨140,-4⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨124,-52⟩ ⟨-1,-2⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,-5⟩ 4) (.leaf ⟨5,11⟩ ⟨144,-16⟩ ⟨1,-3⟩ 3))))
private theorem c_24 : checkTwoVarTree true (507904) (761856) (16384) (8192) (-229376) (884736) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨126,6⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨4,11⟩ ⟨208,0⟩ ⟨1,-3⟩ 2)) (.leaf ⟨4,11⟩ ⟨186,0⟩ ⟨1,-3⟩ 5)))
private theorem c_25 : checkTwoVarTree true (507904) (778240) (16384) (8192) (-229376) (884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-229376) (884736) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-229376) (884736) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY2 t_20 t_27
private theorem c_28 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-229376) (884736) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitX2 t_15 t_28
private theorem c_29 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-229376) (884736) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_15 c_28
private def t_30 : TwoVarTree := .splitY2 t_8 t_29
private theorem c_30 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-229376) (884736) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_8 c_29
private def t_31 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨43,-121⟩ ⟨0,0⟩ 3) (.leaf ⟨21,57⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 4)))) .skip))
private theorem c_31 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-163840) (884736) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨7,11⟩ ⟨148,-32⟩ ⟨-1,-6⟩ 7)) (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 3))))
private theorem c_32 : checkTwoVarTree true (425984) (737280) (32768) (16384) (-163840) (868352) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨11,37⟩ ⟨128,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨10,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨7,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨4,11⟩ ⟨68,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨80,-8⟩ ⟨0,0⟩ 3))))
private theorem c_33 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-163840) (868352) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-163840) (868352) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨7,22⟩ ⟨120,-12⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.leaf ⟨8,21⟩ ⟨184,-40⟩ ⟨0,-6⟩ 5) (.leaf ⟨5,11⟩ ⟨148,-16⟩ ⟨0,-5⟩ 3))))))
private theorem c_35 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-180224) (901120) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨3,11⟩ ⟨60,-4⟩ ⟨0,0⟩ 3) .skip)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,39⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,22⟩ ⟨116,-12⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨7,22⟩ ⟨116,-12⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨28,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨2,6⟩ ⟨88,0⟩ ⟨0,-3⟩ 3))))))
private theorem c_36 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-147456) (901120) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-163840) (901120) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-163840) (884736) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨22,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.leaf ⟨13,38⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨13,36⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨144,-6⟩ ⟨-1,-3⟩ 4))))))
private theorem c_39 : checkTwoVarTree true (475136) (737280) (16384) (16384) (-163840) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.leaf ⟨18,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,11⟩ ⟨192,-32⟩ ⟨0,-5⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨7,11⟩ ⟨136,-14⟩ ⟨1,-7⟩ 4)) (.leaf ⟨12,11⟩ ⟨200,-66⟩ ⟨-1,-6⟩ 6))))
private theorem c_40 : checkTwoVarTree true (507904) (729088) (16384) (8192) (-163840) (884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨10,21⟩ ⟨148,-12⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,11⟩ ⟨164,-16⟩ ⟨1,-6⟩ 3) (.leaf ⟨8,21⟩ ⟨184,-16⟩ ⟨1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5)) (.splitX2 (.leaf ⟨9,21⟩ ⟨178,-26⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨39,0⟩ ⟨0,-1⟩ 5))))
private theorem c_41 : checkTwoVarTree true (507904) (745472) (16384) (8192) (-163840) (884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (507904) (737280) (16384) (16384) (-163840) (884736) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-163840) (884736) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.splitY3 (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨6,21⟩ ⟨182,0⟩ ⟨3,-8⟩ 4)) (.leaf ⟨5,11⟩ ⟨160,-20⟩ ⟨-1,-3⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨5,11⟩ ⟨144,-8⟩ ⟨-1,-4⟩ 5) (.leaf ⟨5,11⟩ ⟨152,-20⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨7,22⟩ ⟨130,0⟩ ⟨0,0⟩ 5))))
private theorem c_44 : checkTwoVarTree true (475136) (761856) (16384) (8192) (-163840) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.leaf ⟨5,11⟩ ⟨116,-4⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨9,21⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨0,0⟩ ⟨144,-18⟩ ⟨-1,-3⟩ 3)) (.splitX2 (.leaf ⟨9,22⟩ ⟨160,-10⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨98,-14⟩ ⟨0,0⟩ 3))))
private theorem c_45 : checkTwoVarTree true (475136) (778240) (16384) (8192) (-163840) (884736) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-163840) (884736) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨140,16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨0,-3⟩ 3)) (.leaf ⟨9,22⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨6,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,11⟩ ⟨178,-16⟩ ⟨1,-3⟩ 4) (.leaf ⟨4,11⟩ ⟨152,16⟩ ⟨0,0⟩ 3))))
private theorem c_47 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-163840) (884736) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-163840) (884736) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-163840) (884736) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitX2 t_38 t_49
private theorem c_50 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-163840) (884736) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitY2 t_31 t_50
private theorem c_51 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-163840) (884736) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_31 c_50
private def t_52 : TwoVarTree := .splitX3 t_30 t_51
private theorem c_52 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-196608) (884736) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_30 c_51
private def t_53 : TwoVarTree := .splitY3 t_7 t_52
private theorem c_53 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-196608) (851968) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_7 c_52
private def t_54 : TwoVarTree := .splitX2 t_2 t_53
private theorem c_54 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-196608) (851968) (65536) (65536) t_54 = true := combine_splitX2 (by decide) c_2 c_53
private def t_55 : TwoVarTree := .splitY2 t_1 t_54
private theorem c_55 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-196608) (851968) (65536) (65536) t_55 = true := combine_splitY2 (by decide) c_1 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-65536) (851968) (65536) (65536) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 (.leaf ⟨13,39⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 2))))) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-21,-50⟩ 8)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3))))))) .skip)))
private theorem c_57 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-65536) (851968) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_58 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-65536) (819200) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨23,-60⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨19,36⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨12,10⟩ ⟨176,-48⟩ ⟨-1,-6⟩ 5))) (.splitX2 .skip (.leaf ⟨13,36⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))))))
private theorem c_59 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-98304) (884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨15,36⟩ ⟨128,0⟩ ⟨0,0⟩ 8) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨46,-119⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨14,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY2 (.leaf ⟨7,18⟩ ⟨90,4⟩ ⟨0,0⟩ 4) (.leaf ⟨8,21⟩ ⟨120,4⟩ ⟨0,0⟩ 3)))))))))
private theorem c_60 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-32768) (884736) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-65536) (884736) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_58 t_61
private theorem c_62 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-65536) (851968) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_58 c_61
private def t_63 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_63 : checkTwoVarTree true (425984) (737280) (32768) (16384) (-65536) (851968) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_64 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-65536) (819200) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨11,38⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨6,19⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨56,-4⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨7,22⟩ ⟨130,-16⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨3,11⟩ ⟨64,-4⟩ ⟨0,0⟩ 3))))))
private theorem c_65 : checkTwoVarTree true (409600) (770048) (16384) (16384) (-98304) (884736) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,21⟩ ⟨116,-12⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 .skip (.leaf ⟨8,37⟩ ⟨178,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨5,37⟩ ⟨180,32⟩ ⟨0,0⟩ 7) (.leaf ⟨9,21⟩ ⟨128,-12⟩ ⟨0,0⟩ 3)))))
private theorem c_66 : checkTwoVarTree true (442368) (761856) (16384) (8192) (-98304) (884736) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨104,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,21⟩ ⟨108,-10⟩ ⟨0,0⟩ 4) (.leaf ⟨7,22⟩ ⟨132,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,11⟩ ⟨72,-8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,22⟩ ⟨162,-32⟩ ⟨0,0⟩ 3))))
private theorem c_67 : checkTwoVarTree true (442368) (778240) (16384) (8192) (-98304) (884736) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (442368) (770048) (16384) (16384) (-98304) (884736) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-98304) (884736) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨7,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨64,-4⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨7,22⟩ ⟨120,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨7,22⟩ ⟨144,-16⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨72,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_70 : checkTwoVarTree true (409600) (770048) (16384) (16384) (-32768) (884736) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.leaf ⟨9,22⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨8,21⟩ ⟨116,-12⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨3,11⟩ ⟨60,0⟩ ⟨0,0⟩ 4) (.leaf ⟨9,22⟩ ⟨146,-16⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨8,21⟩ ⟨128,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_71 : checkTwoVarTree true (442368) (761856) (16384) (8192) (-32768) (884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨136,16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨80,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨96,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨88,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨106,-8⟩ ⟨0,0⟩ 3))))
private theorem c_72 : checkTwoVarTree true (442368) (778240) (16384) (8192) (-32768) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (442368) (770048) (16384) (16384) (-32768) (884736) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-32768) (884736) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitX3 t_69 t_74
private theorem c_75 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-65536) (884736) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := .splitY3 t_64 t_75
private theorem c_76 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-65536) (851968) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_64 c_75
private def t_77 : TwoVarTree := .splitY2 t_63 t_76
private theorem c_77 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-65536) (851968) (65536) (65536) t_77 = true := combine_splitY2 (by decide) c_63 c_76
private def t_78 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_78 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-65536) (819200) (65536) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨14,37⟩ ⟨128,0⟩ ⟨0,0⟩ 7) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨12,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨14,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨6,19⟩ ⟨94,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨10,21⟩ ⟨162,-18⟩ ⟨1,-7⟩ 4) (.leaf ⟨8,21⟩ ⟨124,-4⟩ ⟨0,0⟩ 3))))))
private theorem c_79 : checkTwoVarTree true (475136) (737280) (16384) (16384) (-98304) (884736) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.leaf ⟨10,21⟩ ⟨144,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨17,36⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨8,11⟩ ⟨152,-18⟩ ⟨0,-4⟩ 5)) (.splitX2 (.leaf ⟨17,36⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨10,11⟩ ⟨160,-20⟩ ⟨0,-5⟩ 4))))
private theorem c_80 : checkTwoVarTree true (507904) (729088) (16384) (8192) (-98304) (884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.leaf ⟨5,11⟩ ⟨116,8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨7,11⟩ ⟨156,-18⟩ ⟨0,-5⟩ 4) (.leaf ⟨10,11⟩ ⟨192,-36⟩ ⟨0,-5⟩ 3)) (.splitX2 (.leaf ⟨9,21⟩ ⟨140,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨10,21⟩ ⟨176,-16⟩ ⟨0,0⟩ 3))))
private theorem c_81 : checkTwoVarTree true (507904) (745472) (16384) (8192) (-98304) (884736) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (507904) (737280) (16384) (16384) (-98304) (884736) (32768) (32768) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-98304) (884736) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨15,38⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨15,36⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,21⟩ ⟨112,0⟩ ⟨0,0⟩ 4))))) (.splitY3 (.leaf ⟨11,21⟩ ⟨176,-8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨13,38⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨8,21⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 .skip (.leaf ⟨7,21⟩ ⟨130,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,21⟩ ⟨144,-8⟩ ⟨0,0⟩ 4)))))
private theorem c_84 : checkTwoVarTree true (475136) (737280) (16384) (16384) (-32768) (884736) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.leaf ⟨11,21⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,10⟩ ⟨50,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨10,21⟩ ⟨124,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,21⟩ ⟨144,-12⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨5,10⟩ ⟨56,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨10,21⟩ ⟨136,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,21⟩ ⟨160,-8⟩ ⟨0,0⟩ 3))))
private theorem c_85 : checkTwoVarTree true (507904) (729088) (16384) (8192) (-32768) (884736) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.leaf ⟨8,11⟩ ⟨112,-12⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨5,11⟩ ⟨94,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨5,10⟩ ⟨120,2⟩ ⟨0,0⟩ 3))))
private theorem c_86 : checkTwoVarTree true (507904) (745472) (16384) (8192) (-32768) (884736) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (507904) (737280) (16384) (16384) (-32768) (884736) (32768) (32768) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-32768) (884736) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX3 t_83 t_88
private theorem c_89 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-65536) (884736) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_83 c_88
private def t_90 : TwoVarTree := .splitY3 t_78 t_89
private theorem c_90 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-65536) (851968) (65536) (65536) t_90 = true := combine_splitY3 (by decide) c_78 c_89
private def t_91 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 3)
private theorem c_91 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-65536) (819200) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.leaf ⟨5,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨6,21⟩ ⟨156,0⟩ ⟨2,-6⟩ 4) (.leaf ⟨6,11⟩ ⟨168,-16⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨6,11⟩ ⟨142,0⟩ ⟨1,-5⟩ 4)) (.splitX2 (.leaf ⟨7,22⟩ ⟨144,0⟩ ⟨0,0⟩ 5) (.leaf ⟨4,11⟩ ⟨92,0⟩ ⟨0,0⟩ 3))))
private theorem c_92 : checkTwoVarTree true (475136) (761856) (16384) (8192) (-98304) (884736) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.leaf ⟨5,11⟩ ⟨144,4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,13⟩ ⟨184,-20⟩ ⟨0,-5⟩ 3) (.leaf ⟨5,11⟩ ⟨120,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,11⟩ ⟨120,-12⟩ ⟨0,0⟩ 5)))
private theorem c_93 : checkTwoVarTree true (475136) (778240) (16384) (8192) (-98304) (884736) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-98304) (884736) (32768) (32768) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,5⟩ ⟨72,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨4,11⟩ ⟨108,4⟩ ⟨0,0⟩ 6) (.leaf ⟨5,11⟩ ⟨136,8⟩ ⟨0,0⟩ 4))) (.leaf ⟨6,11⟩ ⟨184,0⟩ ⟨0,0⟩ 5))
private theorem c_95 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-98304) (884736) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-98304) (884736) (32768) (32768) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,11⟩ ⟨112,2⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨5,11⟩ ⟨89,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨122,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨7,14⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,11⟩ ⟨146,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨160,0⟩ ⟨0,0⟩ 4))))
private theorem c_97 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-32768) (884736) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨36,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨5,11⟩ ⟨160,16⟩ ⟨0,0⟩ 5)) (.leaf ⟨4,5⟩ ⟨88,-8⟩ ⟨0,0⟩ 3))
private theorem c_98 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-32768) (884736) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-32768) (884736) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX3 t_96 t_99
private theorem c_100 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-65536) (884736) (65536) (32768) t_100 = true := combine_splitX3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitY3 t_91 t_100
private theorem c_101 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-65536) (851968) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_91 c_100
private def t_102 : TwoVarTree := .splitY2 t_90 t_101
private theorem c_102 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-65536) (851968) (65536) (65536) t_102 = true := combine_splitY2 (by decide) c_90 c_101
private def t_103 : TwoVarTree := .splitX2 t_77 t_102
private theorem c_103 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-65536) (851968) (65536) (65536) t_103 = true := combine_splitX2 (by decide) c_77 c_102
private def t_104 : TwoVarTree := .splitY2 t_62 t_103
private theorem c_104 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-65536) (851968) (65536) (65536) t_104 = true := combine_splitY2 (by decide) c_62 c_103
private def t_105 : TwoVarTree := .splitX2 t_57 t_104
private theorem c_105 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-65536) (851968) (65536) (65536) t_105 = true := combine_splitX2 (by decide) c_57 c_104
private def t_106 : TwoVarTree := .splitY2 t_56 t_105
private theorem c_106 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-65536) (851968) (65536) (65536) t_106 = true := combine_splitY2 (by decide) c_56 c_105
private def t_107 : TwoVarTree := .splitX3 t_55 t_106
private theorem c_107 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-131072) (851968) (131072) (65536) t_107 = true := combine_splitX3 (by decide) c_55 c_106
private def t_108 : TwoVarTree := .skip
private theorem c_108 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-196608) (983040) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .skip
private theorem c_109 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-196608) (983040) (65536) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨3,5⟩ ⟨168,-6⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨156,-34⟩ ⟨-1,-3⟩ 3))))))) .skip)))
private theorem c_110 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-229376) (950272) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨124,-16⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨4,11⟩ ⟨164,-16⟩ ⟨1,-4⟩ 4))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨7,7⟩ ⟨192,-32⟩ ⟨0,-7⟩ 2) .skip)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨-1,-4⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-4⟩ 4) (.leaf ⟨4,11⟩ ⟨164,8⟩ ⟨1,-4⟩ 3)) (.leaf ⟨4,11⟩ ⟨164,-12⟩ ⟨1,-4⟩ 3)))))) .skip)))
private theorem c_111 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-163840) (950272) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-196608) (950272) (65536) (32768) t_112 = true := combine_splitX3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .skip
private theorem c_113 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-196608) (1015808) (65536) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-196608) (983040) (65536) (65536) t_114 = true := combine_splitY3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX2 t_109 t_114
private theorem c_115 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-196608) (983040) (65536) (65536) t_115 = true := combine_splitX2 (by decide) c_109 c_114
private def t_116 : TwoVarTree := .splitY2 t_108 t_115
private theorem c_116 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-196608) (983040) (65536) (65536) t_116 = true := combine_splitY2 (by decide) c_108 c_115
private def t_117 : TwoVarTree := .skip
private theorem c_117 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-65536) (983040) (65536) (65536) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .skip
private theorem c_118 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-65536) (983040) (65536) (65536) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .skip
private theorem c_119 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-98304) (950272) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .skip
private theorem c_120 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-98304) (950272) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .skip
private theorem c_121 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-98304) (933888) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨108,0⟩ ⟨2,-5⟩ 8))) (.splitX2 .skip (.splitY2 (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨3,11⟩ ⟨96,2⟩ ⟨0,0⟩ 4)))))
private theorem c_122 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-98304) (933888) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨10,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨6,11⟩ ⟨154,-16⟩ ⟨1,-5⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨6,11⟩ ⟨140,-16⟩ ⟨1,-6⟩ 4) (.leaf ⟨7,11⟩ ⟨168,-16⟩ ⟨1,-6⟩ 3))))
private theorem c_123 : checkTwoVarTree true (507904) (761856) (16384) (8192) (-98304) (933888) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨152,-8⟩ ⟨1,-5⟩ 7) (.leaf ⟨0,0⟩ ⟨152,16⟩ ⟨1,-5⟩ 4)) (.splitX2 (.leaf ⟨6,11⟩ ⟨160,-16⟩ ⟨1,-6⟩ 5) (.leaf ⟨5,11⟩ ⟨142,0⟩ ⟨0,0⟩ 3)))
private theorem c_124 : checkTwoVarTree true (507904) (778240) (16384) (8192) (-98304) (933888) (32768) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-98304) (933888) (32768) (16384) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitX2 t_122 t_125
private theorem c_126 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-98304) (933888) (32768) (16384) t_126 = true := combine_splitX2 (by decide) c_122 c_125
private def t_127 : TwoVarTree := .splitY2 t_121 t_126
private theorem c_127 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-98304) (933888) (32768) (16384) t_127 = true := combine_splitY2 (by decide) c_121 c_126
private def t_128 : TwoVarTree := .skip
private theorem c_128 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-98304) (966656) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-98304) (950272) (32768) (32768) t_129 = true := combine_splitY3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitX2 t_120 t_129
private theorem c_130 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-98304) (950272) (32768) (32768) t_130 = true := combine_splitX2 (by decide) c_120 c_129
private def t_131 : TwoVarTree := .splitY2 t_119 t_130
private theorem c_131 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-98304) (950272) (32768) (32768) t_131 = true := combine_splitY2 (by decide) c_119 c_130
private def t_132 : TwoVarTree := .skip
private theorem c_132 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-32768) (950272) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .skip
private theorem c_133 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-32768) (950272) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))) (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,21⟩ ⟨166,-16⟩ ⟨0,0⟩ 5))))))
private theorem c_134 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-32768) (933888) (32768) (16384) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨5,11⟩ ⟨114,-16⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨5,11⟩ ⟨124,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨5,11⟩ ⟨120,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨5,11⟩ ⟨128,-16⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.leaf ⟨4,11⟩ ⟨104,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,11⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)))))
private theorem c_135 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-32768) (933888) (32768) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨4,11⟩ ⟨122,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.leaf ⟨6,11⟩ ⟨140,-16⟩ ⟨1,-7⟩ 4) (.leaf ⟨5,11⟩ ⟨114,-6⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨100,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,11⟩ ⟨116,0⟩ ⟨0,0⟩ 4)))
private theorem c_136 : checkTwoVarTree true (507904) (761856) (16384) (8192) (-32768) (933888) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨174,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨148,8⟩ ⟨0,0⟩ 4) (.leaf ⟨5,9⟩ ⟨188,14⟩ ⟨0,0⟩ 3)))
private theorem c_137 : checkTwoVarTree true (507904) (778240) (16384) (8192) (-32768) (933888) (32768) (16384) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitY2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-32768) (933888) (32768) (16384) t_138 = true := combine_splitY2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := .splitX2 t_135 t_138
private theorem c_139 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-32768) (933888) (32768) (16384) t_139 = true := combine_splitX2 (by decide) c_135 c_138
private def t_140 : TwoVarTree := .splitY2 t_134 t_139
private theorem c_140 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-32768) (933888) (32768) (16384) t_140 = true := combine_splitY2 (by decide) c_134 c_139
private def t_141 : TwoVarTree := .skip
private theorem c_141 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-32768) (966656) (32768) (16384) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := .splitY3 t_140 t_141
private theorem c_142 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-32768) (950272) (32768) (32768) t_142 = true := combine_splitY3 (by decide) c_140 c_141
private def t_143 : TwoVarTree := .splitX2 t_133 t_142
private theorem c_143 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-32768) (950272) (32768) (32768) t_143 = true := combine_splitX2 (by decide) c_133 c_142
private def t_144 : TwoVarTree := .splitY2 t_132 t_143
private theorem c_144 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-32768) (950272) (32768) (32768) t_144 = true := combine_splitY2 (by decide) c_132 c_143
private def t_145 : TwoVarTree := .splitX3 t_131 t_144
private theorem c_145 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-65536) (950272) (65536) (32768) t_145 = true := combine_splitX3 (by decide) c_131 c_144
private def t_146 : TwoVarTree := .skip
private theorem c_146 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-65536) (1015808) (65536) (32768) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := .splitY3 t_145 t_146
private theorem c_147 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-65536) (983040) (65536) (65536) t_147 = true := combine_splitY3 (by decide) c_145 c_146
private def t_148 : TwoVarTree := .splitX2 t_118 t_147
private theorem c_148 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-65536) (983040) (65536) (65536) t_148 = true := combine_splitX2 (by decide) c_118 c_147
private def t_149 : TwoVarTree := .splitY2 t_117 t_148
private theorem c_149 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-65536) (983040) (65536) (65536) t_149 = true := combine_splitY2 (by decide) c_117 c_148
private def t_150 : TwoVarTree := .splitX3 t_116 t_149
private theorem c_150 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-131072) (983040) (131072) (65536) t_150 = true := combine_splitX3 (by decide) c_116 c_149
private def t_151 : TwoVarTree := .splitY3 t_107 t_150
private theorem c_151 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-131072) (917504) (131072) (131072) t_151 = true := combine_splitY3 (by decide) c_107 c_150
private def t_152 : TwoVarTree := .splitX2 t_0 t_151
private theorem c_152 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-131072) (917504) (131072) (131072) t_152 = true := combine_splitX2 (by decide) c_0 c_151

def s3_tree_289 : TwoVarTree := t_152
theorem s3_cert_289 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-131072) (917504) (131072) (131072) s3_tree_289 = true := c_152

end DualSmale
