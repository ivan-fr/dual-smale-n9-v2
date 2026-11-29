import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-917504) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨200,84⟩ ⟨0,0⟩ ⟨0,-1⟩ 7) (.splitX2 .skip (.leaf ⟨192,-20⟩ ⟨7,-3⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨192,-20⟩ ⟨7,-3⟩ ⟨0,0⟩ 5)))) .skip))
private theorem c_1 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-655360) (917504) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨71,-107⟩ ⟨0,0⟩ 2))))) .skip)))) .skip)))) .skip)
private theorem c_2 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-655360) (917504) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨57,-29⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨105,-73⟩ ⟨0,0⟩ 4) (.leaf ⟨9,8⟩ ⟨212,16⟩ ⟨0,0⟩ 5)))))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨128,12⟩ ⟨27,-16⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨62,0⟩ ⟨55,-33⟩ ⟨0,0⟩ 1) .skip)) (.leaf ⟨13,6⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))))) .skip)) .skip)
private theorem c_3 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-655360) (917504) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨119,-48⟩ ⟨0,0⟩ 3)) .skip)) (.leaf ⟨13,4⟩ ⟨144,0⟩ ⟨0,0⟩ 3))
private theorem c_4 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-720896) (851968) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨119,-47⟩ ⟨0,0⟩ 3) (.leaf ⟨32,0⟩ ⟨57,-21⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨29,9⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨29,9⟩ ⟨108,0⟩ ⟨0,0⟩ 1))))) (.leaf ⟨13,4⟩ ⟨144,0⟩ ⟨0,0⟩ 5))
private theorem c_5 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-589824) (851968) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-655360) (851968) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-655360) (983040) (131072) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-655360) (917504) (131072) (131072) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨117,-51⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨7,3⟩ ⟨116,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨29,11⟩ ⟨112,0⟩ ⟨0,0⟩ 1))) .skip)) (.leaf ⟨12,5⟩ ⟨184,0⟩ ⟨0,0⟩ 3))
private theorem c_9 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-720896) (851968) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨14,5⟩ ⟨176,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨29,10⟩ ⟨86,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨52,19⟩ ⟨136,-2⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨29,10⟩ ⟨136,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨5,3⟩ ⟨200,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨29,10⟩ ⟨120,0⟩ ⟨0,0⟩ 1))))
private theorem c_10 : checkTwoVarTree true (950272) (344064) (32768) (16384) (-589824) (851968) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,3⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨29,11⟩ ⟨104,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨29,11⟩ ⟨92,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨7,3⟩ ⟨40,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨5,3⟩ ⟨148,-14⟩ ⟨0,0⟩ 2) (.leaf ⟨7,3⟩ ⟨36,0⟩ ⟨0,0⟩ 1))))
private theorem c_11 : checkTwoVarTree true (950272) (376832) (32768) (16384) (-589824) (851968) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (950272) (360448) (32768) (32768) (-589824) (851968) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.leaf ⟨12,5⟩ ⟨184,0⟩ ⟨0,0⟩ 3)
private theorem c_13 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (-589824) (851968) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-589824) (851968) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_9 t_14
private theorem c_15 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-655360) (851968) (131072) (65536) t_15 = true := combine_splitX3 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-655360) (983040) (131072) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-655360) (917504) (131072) (131072) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY2 t_8 t_17
private theorem c_18 : checkTwoVarTree true (983040) (327680) (65536) (65536) (-655360) (917504) (131072) (131072) t_18 = true := combine_splitY2 (by decide) c_8 c_17
private def t_19 : TwoVarTree := .splitX2 t_3 t_18
private theorem c_19 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-655360) (917504) (131072) (131072) t_19 = true := combine_splitX2 (by decide) c_3 c_18
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨204,-12⟩ ⟨0,0⟩ 3))) .skip)))
private theorem c_20 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-720896) (851968) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨42,31⟩ ⟨34,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨48,16⟩ ⟨149,-73⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨12,19⟩ ⟨140,16⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨3,5⟩ ⟨39,3⟩ ⟨0,0⟩ 3) .skip))))) .skip)
private theorem c_21 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-589824) (851968) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨9,11⟩ ⟨200,18⟩ ⟨0,0⟩ 3) (.leaf ⟨10,11⟩ ⟨200,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨176,-32⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨5,5⟩ ⟨78,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨13,6⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨10,11⟩ ⟨152,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨13,6⟩ ⟨212,-40⟩ ⟨0,0⟩ 2)))
private theorem c_22 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-589824) (819200) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨11,11⟩ ⟨192,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_23 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-589824) (884736) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-589824) (851968) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨9,12⟩ ⟨200,0⟩ ⟨0,0⟩ 2)) .skip)) (.leaf ⟨1,2⟩ ⟨148,-2⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨130,-16⟩ ⟨0,0⟩ 1) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨7,9⟩ ⟨200,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,6⟩ ⟨176,-16⟩ ⟨0,0⟩ 2)))
private theorem c_25 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-589824) (819200) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨0,0⟩ 2))))
private theorem c_26 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-589824) (884736) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-589824) (851968) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-589824) (851968) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitX2 t_21 t_28
private theorem c_29 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-589824) (851968) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitX3 t_20 t_29
private theorem c_30 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-655360) (851968) (131072) (65536) t_30 = true := combine_splitX3 (by decide) c_20 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-655360) (983040) (131072) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-655360) (917504) (131072) (131072) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,3⟩ ⟨200,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,7⟩ ⟨192,36⟩ ⟨0,0⟩ 6) (.leaf ⟨8,5⟩ ⟨212,-16⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_33 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-720896) (851968) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,9⟩ ⟨200,24⟩ ⟨0,0⟩ 2))) .skip))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨14,25⟩ ⟨168,24⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨14,15⟩ ⟨128,-16⟩ ⟨0,0⟩ 4)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨5,10⟩ ⟨144,16⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨5,11⟩ ⟨160,16⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨10,7⟩ ⟨160,-48⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨4,9⟩ ⟨200,32⟩ ⟨0,0⟩ 3)))))) .skip)
private theorem c_34 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-589824) (851968) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 6)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨4,11⟩ ⟨184,16⟩ ⟨0,0⟩ 4)) .skip)))
private theorem c_35 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-622592) (819200) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨22,34⟩ ⟨212,26⟩ ⟨1,-1⟩ 2) (.leaf ⟨9,7⟩ ⟨74,-18⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨22,32⟩ ⟨212,24⟩ ⟨1,-1⟩ 2) (.leaf ⟨9,7⟩ ⟨112,-16⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,7⟩ ⟨76,2⟩ ⟨0,0⟩ 3)))))
private theorem c_36 : checkTwoVarTree true (802816) (507904) (16384) (16384) (-557056) (819200) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨116,16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨51,4⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,4⟩ ⟨124,-52⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨3,2⟩ ⟨40,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨3,13⟩ ⟨188,24⟩ ⟨0,0⟩ 6) (.leaf ⟨9,9⟩ ⟨208,-36⟩ ⟨0,0⟩ 2))))
private theorem c_37 : checkTwoVarTree true (835584) (507904) (16384) (16384) (-557056) (819200) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-557056) (819200) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-589824) (819200) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨14,2⟩ ⟨0,0⟩ 3))) .skip))))
private theorem c_40 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-589824) (884736) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-589824) (851968) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_34 t_41
private theorem c_42 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-589824) (851968) (65536) (65536) t_42 = true := combine_splitY2 (by decide) c_34 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨212,28⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨1,2⟩ ⟨70,4⟩ ⟨0,0⟩ 4)) (.leaf ⟨2,1⟩ ⟨200,-8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨13,7⟩ ⟨144,-16⟩ ⟨0,0⟩ 2)))
private theorem c_43 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-589824) (819200) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨200,8⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨1,3⟩ ⟨67,6⟩ ⟨0,0⟩ 5) .skip)) (.leaf ⟨2,1⟩ ⟨212,-8⟩ ⟨0,0⟩ 2)))
private theorem c_44 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-589824) (884736) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-589824) (851968) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,5⟩ ⟨148,34⟩ ⟨0,0⟩ 5) (.leaf ⟨8,5⟩ ⟨192,16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,5⟩ ⟨212,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨13,7⟩ ⟨144,-8⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨4,1⟩ ⟨208,-28⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨2,7⟩ ⟨140,16⟩ ⟨0,0⟩ 4) (.leaf ⟨4,7⟩ ⟨200,-76⟩ ⟨0,0⟩ 2)) (.leaf ⟨8,5⟩ ⟨218,-38⟩ ⟨0,0⟩ 2))))
private theorem c_46 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-589824) (851968) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-589824) (851968) (65536) (65536) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_42 t_47
private theorem c_48 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-589824) (851968) (65536) (65536) t_48 = true := combine_splitX2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := .splitX3 t_33 t_48
private theorem c_49 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-655360) (851968) (131072) (65536) t_49 = true := combine_splitX3 (by decide) c_33 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-655360) (983040) (131072) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-655360) (917504) (131072) (131072) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_32 t_51
private theorem c_52 : checkTwoVarTree true (851968) (458752) (65536) (65536) (-655360) (917504) (131072) (131072) t_52 = true := combine_splitY2 (by decide) c_32 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨7,3⟩ ⟨52,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY3 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 7) .skip)) .skip)
private theorem c_53 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-720896) (851968) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨7,3⟩ ⟨48,0⟩ ⟨0,0⟩ 5) (.leaf ⟨29,12⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨7,3⟩ ⟨152,-24⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,3⟩ ⟨112,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_54 : checkTwoVarTree true (950272) (409600) (32768) (16384) (-589824) (851968) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.splitX3 (.leaf ⟨7,3⟩ ⟨80,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))
private theorem c_55 : checkTwoVarTree true (950272) (442368) (32768) (16384) (-589824) (851968) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (950272) (425984) (32768) (32768) (-589824) (851968) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (-589824) (851968) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-589824) (851968) (65536) (65536) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_53 t_58
private theorem c_59 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-655360) (851968) (131072) (65536) t_59 = true := combine_splitX3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-655360) (983040) (131072) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-655360) (917504) (131072) (131072) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨12,7⟩ ⟨184,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨12,7⟩ ⟨184,0⟩ ⟨0,0⟩ 3)) .skip)) .skip)
private theorem c_62 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-655360) (917504) (131072) (131072) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (983040) (458752) (65536) (65536) (-655360) (917504) (131072) (131072) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_52 t_63
private theorem c_64 : checkTwoVarTree true (917504) (458752) (131072) (65536) (-655360) (917504) (131072) (131072) t_64 = true := combine_splitX2 (by decide) c_52 c_63
private def t_65 : TwoVarTree := .splitY2 t_19 t_64
private theorem c_65 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-655360) (917504) (131072) (131072) t_65 = true := combine_splitY2 (by decide) c_19 c_64
private def t_66 : TwoVarTree := .splitX2 t_2 t_65
private theorem c_66 : checkTwoVarTree true (786432) (393216) (262144) (131072) (-655360) (917504) (131072) (131072) t_66 = true := combine_splitX2 (by decide) c_2 c_65
private def t_67 : TwoVarTree := .splitY2 t_1 t_66
private theorem c_67 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-655360) (917504) (131072) (131072) t_67 = true := combine_splitY2 (by decide) c_1 c_66
private def t_68 : TwoVarTree := .splitX3 t_0 t_67
private theorem c_68 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-786432) (917504) (262144) (131072) t_68 = true := combine_splitX3 (by decide) c_0 c_67

def s3_tree_158 : TwoVarTree := t_68
theorem s3_cert_158 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-786432) (917504) (262144) (131072) s3_tree_158 = true := c_68

end DualSmale
