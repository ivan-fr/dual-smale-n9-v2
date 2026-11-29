import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨168,38⟩ ⟨0,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))))
private theorem c_0 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-655360) (-720896) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨186,-20⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.splitY3 (.leaf ⟨176,-32⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨168,-48⟩ ⟨0,0⟩ ⟨0,-1⟩ 5)))))
private theorem c_1 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-720896) (-753664) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨202,-8⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_2 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-720896) (-688128) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 7)) (.splitY3 (.splitY2 (.leaf ⟨154,-10⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-720896) (-688128) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 4)) (.splitY2 (.leafQ3 4) (.leafQ3 3)))
private theorem c_4 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-753664) (-688128) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨188,4⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_5 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-688128) (-704512) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨32,0⟩ ⟨0,-7⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_6 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-688128) (-671744) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-688128) (-688128) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-720896) (-688128) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX2 t_3 t_8
private theorem c_9 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-720896) (-688128) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitY2 t_2 t_9
private theorem c_10 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-720896) (-688128) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_2 c_9
private def t_11 : TwoVarTree := .splitY3 t_1 t_10
private theorem c_11 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-720896) (-720896) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.splitX2 (.leaf ⟨218,-76⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,0⟩ 2)))
private theorem c_12 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-589824) (-753664) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_13 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-589824) (-753664) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨204,-12⟩ ⟨0,0⟩ ⟨1,-1⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_14 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-589824) (-753664) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-589824) (-753664) (65536) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-589824) (-753664) (65536) (32768) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_17 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-589824) (-688128) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-589824) (-720896) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_11 t_18
private theorem c_19 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-655360) (-720896) (131072) (65536) t_19 = true := combine_splitX3 (by decide) c_11 c_18
private def t_20 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨212,26⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.leafQ3 5) (.splitY3 (.splitY2 .skip (.leafQ3 4)) (.leafQ3 7)))))))
private theorem c_20 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-720896) (-753664) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.leafQ3 5))))) (.splitY2 .skip (.splitX2 (.leaf ⟨178,-32⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.leafQ3 4))))))
private theorem c_21 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-753664) (-753664) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨5,-25⟩ ⟨0,0⟩ 6)))))
private theorem c_22 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-688128) (-770048) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leafQ3 4))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,36⟩ 6)) (.leaf ⟨128,0⟩ ⟨3,-41⟩ ⟨0,0⟩ 8))) (.splitY2 .skip (.splitX2 (.leafQ3 7) (.leaf ⟨106,2⟩ ⟨3,-43⟩ ⟨0,0⟩ 5)))))
private theorem c_23 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-688128) (-770048) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨112,12⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,-8⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨112,-12⟩ 4))) (.splitX2 (.leafQ3 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨102,14⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-16⟩ 3)))))
private theorem c_24 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-704512) (-770048) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,8⟩ 4)) (.leaf ⟨128,0⟩ ⟨8,-41⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,4⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨102,8⟩ 3) (.leaf ⟨34,0⟩ ⟨3,-17⟩ ⟨0,0⟩ 3))))
private theorem c_25 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-671744) (-778240) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,12⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,12⟩ 4)) (.leaf ⟨104,16⟩ ⟨9,-43⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨92,4⟩ ⟨5,-42⟩ ⟨0,0⟩ 4) (.leaf ⟨32,4⟩ ⟨3,-17⟩ ⟨0,0⟩ 3)))
private theorem c_26 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-671744) (-761856) (16384) (8192) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-671744) (-770048) (16384) (16384) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_24 t_27
private theorem c_28 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-688128) (-770048) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitX2 t_23 t_28
private theorem c_29 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-688128) (-770048) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitY2 t_22 t_29
private theorem c_30 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-688128) (-770048) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_22 c_29
private def t_31 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨84,2⟩ ⟨6,-25⟩ ⟨0,0⟩ 5)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_31 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-688128) (-737280) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 5)) (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨1,-13⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,-46⟩ ⟨0,0⟩ 3) (.leaf ⟨55,1⟩ ⟨2,-22⟩ ⟨0,0⟩ 3))) (.leaf ⟨64,0⟩ ⟨1,-13⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-688128) (-737280) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨128,0⟩ ⟨8,-41⟩ ⟨0,0⟩ 4)) (.splitX2 (.leafQ3 4) (.leafQ3 6))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 8)) (.splitX2 (.leafQ3 4) (.leafQ3 4))))
private theorem c_33 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-704512) (-737280) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨132,4⟩ ⟨7,-45⟩ ⟨0,0⟩ 3) (.leaf ⟨110,8⟩ ⟨9,-44⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨96,0⟩ ⟨6,-43⟩ ⟨0,0⟩ 3) (.leaf ⟨136,0⟩ ⟨13,-70⟩ ⟨0,0⟩ 3)))
private theorem c_34 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-671744) (-737280) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-688128) (-737280) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-688128) (-737280) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitY2 t_31 t_36
private theorem c_37 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-688128) (-737280) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .splitY3 t_30 t_37
private theorem c_38 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-688128) (-753664) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .splitX3 t_21 t_38
private theorem c_39 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-720896) (-753664) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_21 c_38
private def t_40 : TwoVarTree := .splitX2 t_20 t_39
private theorem c_40 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-720896) (-753664) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_20 c_39
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 7) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨176,-8⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leafQ3 4) (.leafQ3 7))))
private theorem c_41 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-753664) (-753664) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 6)) (.splitX3 (.leafQ3 5) (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 5))))
private theorem c_42 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-688128) (-770048) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.splitY2 (.leafQ3 4) .skip))))
private theorem c_43 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-688128) (-770048) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-688128) (-770048) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨-3,-45⟩ ⟨0,0⟩ 4))))
private theorem c_45 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-688128) (-737280) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 8)))
private theorem c_46 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-688128) (-737280) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-688128) (-737280) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY3 t_44 t_47
private theorem c_48 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-688128) (-753664) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitX3 t_41 t_48
private theorem c_49 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-720896) (-753664) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_41 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 7) (.splitX3 .skip (.splitY3 .skip (.leafQ3 4)))) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨128,0⟩ 4) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 5))) .skip))
private theorem c_50 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-753664) (-753664) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.leafQ3 5) (.leafQ3 4))
private theorem c_51 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-704512) (-770048) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,-16⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,-6⟩ 3))) (.splitX2 (.leafQ3 4) (.leaf ⟨32,2⟩ ⟨1,-24⟩ ⟨0,0⟩ 4)))
private theorem c_52 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-671744) (-778240) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨31,0⟩ ⟨1,-17⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨148,0⟩ ⟨-1,-102⟩ ⟨0,0⟩ 3) (.leaf ⟨32,4⟩ ⟨1,-25⟩ ⟨0,0⟩ 3)))
private theorem c_53 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-671744) (-761856) (16384) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-671744) (-770048) (16384) (16384) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX3 t_51 t_54
private theorem c_55 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-688128) (-770048) (32768) (16384) t_55 = true := combine_splitX3 (by decide) c_51 c_54
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨128,14⟩ ⟨15,-94⟩ ⟨0,0⟩ 7)) .skip) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 5)) .skip)) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨128,0⟩ ⟨7,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨35,1⟩ ⟨4,-24⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨104,0⟩ ⟨7,-66⟩ ⟨0,0⟩ 3) (.leaf ⟨142,2⟩ ⟨16,-99⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_56 : checkTwoVarTree false (491520) (950272) (32768) (32768) (-688128) (-770048) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (458752) (950272) (65536) (32768) (-688128) (-770048) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree false (458752) (1015808) (65536) (32768) (-688128) (-770048) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-688128) (-770048) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨144,12⟩ ⟨1,-72⟩ ⟨0,0⟩ 3) (.leaf ⟨128,8⟩ ⟨4,-71⟩ ⟨0,0⟩ 2)) (.leafQ3 8)) (.splitY2 (.leaf ⟨144,4⟩ ⟨3,-74⟩ ⟨0,0⟩ 3) (.leaf ⟨74,-2⟩ ⟨1,-54⟩ ⟨0,0⟩ 3))))
private theorem c_60 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-688128) (-737280) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 5)) (.splitX2 (.leaf ⟨108,4⟩ ⟨7,-69⟩ ⟨0,0⟩ 2) (.leaf ⟨142,2⟩ ⟨16,-103⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_61 : checkTwoVarTree false (491520) (950272) (32768) (32768) (-688128) (-737280) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (458752) (950272) (65536) (32768) (-688128) (-737280) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree false (458752) (1015808) (65536) (32768) (-688128) (-737280) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-688128) (-737280) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY3 t_59 t_64
private theorem c_65 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-688128) (-753664) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .splitX3 t_50 t_65
private theorem c_66 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-720896) (-753664) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_50 c_65
private def t_67 : TwoVarTree := .splitX2 t_49 t_66
private theorem c_67 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-720896) (-753664) (65536) (32768) t_67 = true := combine_splitX2 (by decide) c_49 c_66
private def t_68 : TwoVarTree := .splitY2 t_40 t_67
private theorem c_68 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-720896) (-753664) (65536) (32768) t_68 = true := combine_splitY2 (by decide) c_40 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨186,-24⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.splitY2 .skip (.leaf ⟨190,-28⟩ ⟨0,0⟩ ⟨0,-1⟩ 5))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨45,0⟩ ⟨1,-7⟩ ⟨0,0⟩ 7)) (.splitX3 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨-1,-28⟩ ⟨0,0⟩ 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_69 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-720896) (-688128) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.leafQ3 4)))) (.splitX2 (.leaf ⟨172,-30⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leafQ3 3) (.leafQ3 7))))
private theorem c_70 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-753664) (-704512) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.leafQ3 4)))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_71 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-753664) (-671744) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-753664) (-688128) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leaf ⟨128,0⟩ ⟨2,-27⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.splitX2 (.leaf ⟨116,10⟩ ⟨6,-59⟩ ⟨0,0⟩ 3) (.leaf ⟨128,2⟩ ⟨13,-70⟩ ⟨0,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_73 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-688128) (-688128) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-720896) (-688128) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_69 t_74
private theorem c_75 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-720896) (-688128) (65536) (32768) t_75 = true := combine_splitX2 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_76 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-753664) (-704512) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_77 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-753664) (-671744) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-753664) (-688128) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨-3,-47⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.splitX3 (.leafQ3 3) (.leaf ⟨136,-8⟩ ⟨-10,-111⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_79 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-688128) (-704512) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨57,4⟩ ⟨1,-22⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-3,-46⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitX3 (.leafQ3 2) (.leaf ⟨128,0⟩ ⟨5,-80⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.leaf ⟨0,9⟩ ⟨8,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_80 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-688128) (-671744) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-688128) (-688128) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX3 t_78 t_81
private theorem c_82 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-720896) (-688128) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_78 c_81
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4))) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip))
private theorem c_83 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-753664) (-688128) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leafQ3 5) (.splitY2 (.leaf ⟨144,12⟩ ⟨3,-76⟩ ⟨0,0⟩ 2) (.leaf ⟨19,155⟩ ⟨112,-12⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨136,6⟩ ⟨3,-76⟩ ⟨0,0⟩ 3) (.leaf ⟨11,143⟩ ⟨112,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨17,68⟩ ⟨48,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨17,139⟩ ⟨112,2⟩ ⟨0,0⟩ 2)) .skip)) .skip)
private theorem c_84 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-688128) (-688128) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-720896) (-688128) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX2 t_82 t_85
private theorem c_86 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-720896) (-688128) (65536) (32768) t_86 = true := combine_splitX2 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitY2 t_75 t_86
private theorem c_87 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-720896) (-688128) (65536) (32768) t_87 = true := combine_splitY2 (by decide) c_75 c_86
private def t_88 : TwoVarTree := .splitY3 t_68 t_87
private theorem c_88 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-720896) (-720896) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_68 c_87
private def t_89 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨112,0⟩ ⟨2,-15⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨96,0⟩ ⟨3,-14⟩ ⟨0,0⟩ 2)) (.leaf ⟨82,0⟩ ⟨3,-14⟩ ⟨0,0⟩ 3))))
private theorem c_89 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-589824) (-720896) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨144,0⟩ ⟨5,-14⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨104,-16⟩ ⟨3,-14⟩ ⟨0,0⟩ 2)) (.leaf ⟨90,-16⟩ ⟨3,-14⟩ ⟨0,0⟩ 2)))
private theorem c_90 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-589824) (-720896) (65536) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨120,0⟩ ⟨1,-41⟩ ⟨0,0⟩ 4) (.leaf ⟨120,16⟩ ⟨4,-49⟩ ⟨0,0⟩ 4))) (.leaf ⟨64,8⟩ ⟨4,-13⟩ ⟨0,0⟩ 3)) (.leaf ⟨33,0⟩ ⟨2,-7⟩ ⟨0,0⟩ 3))
private theorem c_91 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-589824) (-720896) (65536) (65536) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨142,0⟩ ⟨7,-45⟩ ⟨0,0⟩ 4) (.leaf ⟨122,4⟩ ⟨9,-44⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨7,-43⟩ ⟨0,0⟩ 4)) (.leaf ⟨92,0⟩ ⟨5,-27⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,2⟩ ⟨5,-27⟩ ⟨0,0⟩ 3))
private theorem c_92 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-589824) (-720896) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-589824) (-720896) (65536) (65536) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_90 t_93
private theorem c_94 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-589824) (-720896) (65536) (65536) t_94 = true := combine_splitY2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := .splitX2 t_89 t_94
private theorem c_95 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-589824) (-720896) (65536) (65536) t_95 = true := combine_splitX2 (by decide) c_89 c_94
private def t_96 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨218,-20⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨49,4⟩ ⟨1,-14⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,0⟩ ⟨2,-29⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨208,-16⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨80,2⟩ ⟨4,-27⟩ ⟨0,0⟩ 3)) (.leaf ⟨144,8⟩ ⟨9,-55⟩ ⟨0,0⟩ 4)))
private theorem c_96 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-589824) (-720896) (65536) (65536) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨200,-6⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨5,-79⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨5,-79⟩ ⟨0,0⟩ 4))
private theorem c_97 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-589824) (-720896) (65536) (65536) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨3,128⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨112,-4⟩ ⟨-8,-73⟩ ⟨0,0⟩ 2)) (.leaf ⟨-3,160⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,8⟩ ⟨-7,-102⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨64,0⟩ ⟨-5,-58⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨-9,-117⟩ ⟨0,0⟩ 4))
private theorem c_98 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-589824) (-720896) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-589824) (-720896) (65536) (65536) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY2 t_96 t_99
private theorem c_100 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-589824) (-720896) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨192,-24⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitX2 (.leaf ⟨0,73⟩ ⟨48,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,156⟩ ⟨112,-2⟩ ⟨0,0⟩ 3))) (.leaf ⟨104,-4⟩ ⟨2,-47⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,61⟩ ⟨32,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨9,-68⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨14,159⟩ ⟨96,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨10,-75⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_101 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-589824) (-720896) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-589824) (-720896) (65536) (65536) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY2 t_95 t_102
private theorem c_103 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-589824) (-720896) (65536) (65536) t_103 = true := combine_splitY2 (by decide) c_95 c_102
private def t_104 : TwoVarTree := .splitX3 t_88 t_103
private theorem c_104 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-655360) (-720896) (131072) (65536) t_104 = true := combine_splitX3 (by decide) c_88 c_103
private def t_105 : TwoVarTree := .splitX2 t_19 t_104
private theorem c_105 : checkTwoVarTree false (262144) (917504) (262144) (131072) (-655360) (-720896) (131072) (65536) t_105 = true := combine_splitX2 (by decide) c_19 c_104
private def t_106 : TwoVarTree := .splitY2 t_0 t_105
private theorem c_106 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-655360) (-720896) (131072) (65536) t_106 = true := combine_splitY2 (by decide) c_0 c_105
private def t_107 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitY3 (.splitX2 .skip (.splitX3 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_107 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-655360) (-589824) (131072) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨188,-56⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_108 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-720896) (-622592) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨174,-12⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨160,-32⟩ ⟨0,0⟩ ⟨0,-1⟩ 7) (.splitY2 (.leafQ3 3) (.leafQ3 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_109 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-720896) (-622592) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-720896) (-622592) (65536) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_111 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-720896) (-557056) (65536) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY3 t_110 t_111
private theorem c_112 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-720896) (-589824) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_113 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-589824) (-589824) (65536) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-655360) (-589824) (131072) (65536) t_114 = true := combine_splitX3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leafQ3 7))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 3) (.leafQ3 4)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_115 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-720896) (-622592) (65536) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_116 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-753664) (-638976) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨96,4⟩ ⟨8,-47⟩ ⟨0,0⟩ 4))))
private theorem c_117 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-753664) (-606208) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY3 t_116 t_117
private theorem c_118 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-753664) (-622592) (32768) (32768) t_118 = true := combine_splitY3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_119 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-688128) (-622592) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-720896) (-622592) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX2 t_115 t_120
private theorem c_121 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-720896) (-622592) (65536) (32768) t_121 = true := combine_splitX2 (by decide) c_115 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_122 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-753664) (-622592) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_123 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-688128) (-622592) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX3 t_122 t_123
private theorem c_124 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-720896) (-622592) (65536) (32768) t_124 = true := combine_splitX3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip) (.splitY2 (.splitX2 (.leafQ3 6) (.splitX3 (.leafQ3 2) (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_125 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-753664) (-622592) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨24,167⟩ ⟨112,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨15,-113⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_126 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-688128) (-622592) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX3 t_125 t_126
private theorem c_127 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-720896) (-622592) (65536) (32768) t_127 = true := combine_splitX3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitX2 t_124 t_127
private theorem c_128 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-720896) (-622592) (65536) (32768) t_128 = true := combine_splitX2 (by decide) c_124 c_127
private def t_129 : TwoVarTree := .splitY2 t_121 t_128
private theorem c_129 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-720896) (-622592) (65536) (32768) t_129 = true := combine_splitY2 (by decide) c_121 c_128
private def t_130 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_130 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-720896) (-557056) (65536) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_131 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-720896) (-557056) (65536) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 4)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))
private theorem c_132 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-720896) (-557056) (65536) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-720896) (-557056) (65536) (32768) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitY2 t_130 t_133
private theorem c_134 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-720896) (-557056) (65536) (32768) t_134 = true := combine_splitY2 (by decide) c_130 c_133
private def t_135 : TwoVarTree := .splitY3 t_129 t_134
private theorem c_135 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-720896) (-589824) (65536) (65536) t_135 = true := combine_splitY3 (by decide) c_129 c_134
private def t_136 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_136 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-589824) (-589824) (65536) (65536) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX3 t_135 t_136
private theorem c_137 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-655360) (-589824) (131072) (65536) t_137 = true := combine_splitX3 (by decide) c_135 c_136
private def t_138 : TwoVarTree := .splitX2 t_114 t_137
private theorem c_138 : checkTwoVarTree false (262144) (917504) (262144) (131072) (-655360) (-589824) (131072) (65536) t_138 = true := combine_splitX2 (by decide) c_114 c_137
private def t_139 : TwoVarTree := .splitY2 t_107 t_138
private theorem c_139 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-655360) (-589824) (131072) (65536) t_139 = true := combine_splitY2 (by decide) c_107 c_138
private def t_140 : TwoVarTree := .splitY3 t_106 t_139
private theorem c_140 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-655360) (-655360) (131072) (131072) t_140 = true := combine_splitY3 (by decide) c_106 c_139

def s2_tree_80 : TwoVarTree := t_140
theorem s2_cert_80 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-655360) (-655360) (131072) (131072) s2_tree_80 = true := c_140

end DualSmale
