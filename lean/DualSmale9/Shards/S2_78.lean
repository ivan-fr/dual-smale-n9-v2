import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-917504) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.splitX3 .skip (.leaf ⟨216,18⟩ ⟨0,0⟩ ⟨1,0⟩ 3))))))))
private theorem c_1 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-655360) (-917504) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (262144) (917504) (262144) (131072) (-655360) (-983040) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4))))) (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨166,-28⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)))))))
private theorem c_3 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-720896) (-851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨182,-40⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitY3 (.leaf ⟨176,-48⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitY2 (.leaf ⟨184,-56⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨182,-40⟩ ⟨0,0⟩ ⟨1,-1⟩ 4))))))
private theorem c_4 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-589824) (-884736) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.leaf ⟨148,48⟩ ⟨0,0⟩ ⟨1,0⟩ 4)))
private theorem c_5 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-589824) (-819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨180,-56⟩ ⟨0,0⟩ ⟨1,-1⟩ 5))
private theorem c_6 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-589824) (-819200) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitY2 (.leaf ⟨194,-12⟩ ⟨0,0⟩ ⟨1,-1⟩ 5) (.splitX2 (.leaf ⟨186,4⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨176,8⟩ ⟨0,0⟩ ⟨1,-1⟩ 7)))) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨186,-64⟩ ⟨0,0⟩ ⟨1,-1⟩ 2)) (.leaf ⟨202,-68⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨198,-48⟩ ⟨0,0⟩ ⟨1,-1⟩ 6)))
private theorem c_7 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-589824) (-819200) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-589824) (-819200) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_5 t_8
private theorem c_9 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-589824) (-819200) (65536) (32768) t_9 = true := combine_splitY2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitY3 t_4 t_9
private theorem c_10 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-589824) (-851968) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .splitX3 t_3 t_10
private theorem c_11 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-655360) (-851968) (131072) (65536) t_11 = true := combine_splitX3 (by decide) c_3 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-720896) (-884736) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-720896) (-819200) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-753664) (-819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-688128) (-835584) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-688128) (-802816) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.leaf ⟨168,4⟩ ⟨0,0⟩ ⟨1,-1⟩ 5)
private theorem c_17 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-688128) (-802816) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.leaf ⟨160,8⟩ ⟨0,0⟩ ⟨1,-1⟩ 6)
private theorem c_18 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-704512) (-802816) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨146,-12⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨96,36⟩ 2) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 3))))
private theorem c_19 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-671744) (-811008) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨8,-41⟩ ⟨0,0⟩ 7)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨96,36⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-4⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-8⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨124,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨124,0⟩ 4)))))
private theorem c_20 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-671744) (-794624) (16384) (8192) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-671744) (-802816) (16384) (16384) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX3 t_18 t_21
private theorem c_22 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-688128) (-802816) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitX2 t_17 t_22
private theorem c_23 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-688128) (-802816) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .splitY2 t_16 t_23
private theorem c_24 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-688128) (-802816) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitY3 t_15 t_24
private theorem c_25 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-688128) (-819200) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_15 c_24
private def t_26 : TwoVarTree := .splitX3 t_14 t_25
private theorem c_26 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-720896) (-819200) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_14 c_25
private def t_27 : TwoVarTree := .splitX2 t_13 t_26
private theorem c_27 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-720896) (-819200) (65536) (32768) t_27 = true := combine_splitX2 (by decide) c_13 c_26
private def t_28 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨162,16⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitX3 (.leafQ3 7) (.leaf ⟨148,4⟩ ⟨0,0⟩ ⟨1,-1⟩ 5))) (.splitX2 (.leaf ⟨174,-18⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨128,0⟩ 5) (.splitY3 (.leafQ3 5) (.leafQ3 5)))))))
private theorem c_28 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-720896) (-819200) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-753664) (-819200) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-688128) (-835584) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3)
private theorem c_31 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-704512) (-802816) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨150,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨112,2⟩ 2) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨102,24⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨120,42⟩ 2) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨108,24⟩ 3)) (.leaf ⟨128,16⟩ ⟨3,-95⟩ ⟨0,0⟩ 5)))
private theorem c_32 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-671744) (-811008) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨114,34⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨100,38⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,32⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,-10⟩ 3))) (.splitX2 (.leafQ3 5) (.leaf ⟨128,10⟩ ⟨3,-95⟩ ⟨0,0⟩ 6)))
private theorem c_33 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-671744) (-794624) (16384) (8192) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-671744) (-802816) (16384) (16384) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-688128) (-802816) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨120,48⟩ 4) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨108,50⟩ 5)) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨7,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨140,12⟩ ⟨15,-95⟩ ⟨0,0⟩ 5)) .skip) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨7,-63⟩ ⟨0,0⟩ 3) (.leaf ⟨142,0⟩ ⟨15,-95⟩ ⟨0,0⟩ 7)) .skip)))
private theorem c_36 : checkTwoVarTree false (491520) (950272) (32768) (32768) (-688128) (-802816) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (458752) (950272) (65536) (32768) (-688128) (-802816) (32768) (16384) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .skip
private theorem c_38 : checkTwoVarTree false (458752) (1015808) (65536) (32768) (-688128) (-802816) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-688128) (-802816) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_30 t_39
private theorem c_40 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-688128) (-819200) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_30 c_39
private def t_41 : TwoVarTree := .splitX3 t_29 t_40
private theorem c_41 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-720896) (-819200) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_29 c_40
private def t_42 : TwoVarTree := .splitX2 t_28 t_41
private theorem c_42 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-720896) (-819200) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_28 c_41
private def t_43 : TwoVarTree := .splitY2 t_27 t_42
private theorem c_43 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-720896) (-819200) (65536) (32768) t_43 = true := combine_splitY2 (by decide) c_27 c_42
private def t_44 : TwoVarTree := .splitY3 t_12 t_43
private theorem c_44 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-720896) (-851968) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_12 c_43
private def t_45 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨212,-24⟩ ⟨0,0⟩ ⟨1,-1⟩ 5)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-3,-26⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨64,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,-25⟩ ⟨0,0⟩ 3)))))))
private theorem c_45 : checkTwoVarTree false (327680) (851968) (65536) (65536) (-589824) (-851968) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.splitX3 .skip (.leaf ⟨160,58⟩ ⟨3,-4⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨190,-40⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨168,-48⟩ ⟨0,0⟩ ⟨1,-1⟩ 4))) (.splitY2 (.leaf ⟨152,40⟩ ⟨0,0⟩ ⟨1,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨6,-25⟩ ⟨0,0⟩ 3))))))
private theorem c_46 : checkTwoVarTree false (458752) (819200) (65536) (32768) (-589824) (-851968) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 .skip (.splitY3 .skip (.leaf ⟨218,-60⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)))
private theorem c_47 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-589824) (-884736) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.leaf ⟨170,-32⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitY3 (.leaf ⟨182,-16⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨136,0⟩ ⟨1,-45⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨3,-43⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨64,0⟩ ⟨1,-13⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))))
private theorem c_48 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-622592) (-819200) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨1,-26⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨3,-25⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,-25⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨218,-68⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨41,2⟩ ⟨1,-13⟩ ⟨0,0⟩ 2))))
private theorem c_49 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-557056) (-819200) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-589824) (-819200) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_47 t_50
private theorem c_51 : checkTwoVarTree false (425984) (884736) (32768) (32768) (-589824) (-851968) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 5)))) (.splitY2 (.leaf ⟨208,-66⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨190,-56⟩ ⟨0,0⟩ ⟨1,-1⟩ 2)) (.leaf ⟨128,0⟩ ⟨7,-40⟩ ⟨0,0⟩ 5))))
private theorem c_52 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-589824) (-884736) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 8)))) (.leaf ⟨190,-32⟩ ⟨0,0⟩ ⟨1,-1⟩ 3))
private theorem c_53 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-622592) (-835584) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨58,6⟩ ⟨4,-21⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨104,-8⟩ 7) (.leaf ⟨102,0⟩ ⟨5,-42⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨142,0⟩ ⟨12,-67⟩ ⟨0,0⟩ 4))))
private theorem c_54 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-638976) (-811008) (16384) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨124,0⟩ ⟨9,-43⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨96,8⟩ ⟨5,-42⟩ ⟨0,0⟩ 4) (.leaf ⟨35,1⟩ ⟨3,-17⟩ ⟨0,0⟩ 4)))
private theorem c_55 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-638976) (-794624) (16384) (8192) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-638976) (-802816) (16384) (16384) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨188,-46⟩ ⟨0,0⟩ ⟨1,-1⟩ 2))
private theorem c_57 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-606208) (-802816) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-622592) (-802816) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY3 t_53 t_58
private theorem c_59 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-622592) (-819200) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨4,-25⟩ ⟨0,0⟩ 3) (.leaf ⟨136,-56⟩ ⟨-15,-47⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨128,0⟩ ⟨6,-43⟩ ⟨0,0⟩ 4) (.leaf ⟨52,4⟩ ⟨4,-23⟩ ⟨0,0⟩ 5)))
private theorem c_60 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-557056) (-819200) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-589824) (-819200) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_52 t_61
private theorem c_62 : checkTwoVarTree false (491520) (884736) (32768) (32768) (-589824) (-851968) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_52 c_61
private def t_63 : TwoVarTree := .splitX2 t_51 t_62
private theorem c_63 : checkTwoVarTree false (458752) (884736) (65536) (32768) (-589824) (-851968) (65536) (65536) t_63 = true := combine_splitX2 (by decide) c_51 c_62
private def t_64 : TwoVarTree := .splitY2 t_46 t_63
private theorem c_64 : checkTwoVarTree false (458752) (851968) (65536) (65536) (-589824) (-851968) (65536) (65536) t_64 = true := combine_splitY2 (by decide) c_46 c_63
private def t_65 : TwoVarTree := .splitX2 t_45 t_64
private theorem c_65 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-589824) (-851968) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_45 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨208,-48⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨212,-42⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)) (.splitY3 (.leaf ⟨172,-32⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitX2 (.leaf ⟨172,-32⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 6))) .skip)))))
private theorem c_66 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-589824) (-884736) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitX3 .skip (.splitY3 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) .skip)))) .skip))
private theorem c_67 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-622592) (-884736) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-41⟩ ⟨0,0⟩ 8) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨196,-56⟩ ⟨0,0⟩ ⟨1,-1⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,-65⟩ ⟨0,0⟩ 4) (.leaf ⟨186,-48⟩ ⟨0,0⟩ ⟨1,-1⟩ 2)) (.leaf ⟨64,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 3))))
private theorem c_68 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-557056) (-884736) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨174,-48⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨64,0⟩ ⟨5,-32⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_69 : checkTwoVarTree false (491520) (950272) (32768) (32768) (-557056) (-884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree false (458752) (950272) (65536) (32768) (-557056) (-884736) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree false (458752) (1015808) (65536) (32768) (-557056) (-884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-557056) (-884736) (32768) (32768) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX3 t_67 t_72
private theorem c_73 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-589824) (-884736) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .splitX2 t_66 t_73
private theorem c_74 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-589824) (-884736) (65536) (32768) t_74 = true := combine_splitX2 (by decide) c_66 c_73
private def t_75 : TwoVarTree := (.splitX2 (.leaf ⟨174,-16⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨162,-16⟩ ⟨0,0⟩ ⟨1,-1⟩ 5))
private theorem c_75 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-622592) (-835584) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.leaf ⟨180,10⟩ ⟨0,0⟩ ⟨1,-1⟩ 4)
private theorem c_76 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-622592) (-835584) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨128,0⟩ ⟨-9,-94⟩ ⟨0,0⟩ 4)) .skip) (.splitY2 (.splitX2 (.leaf ⟨180,20⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨64,0⟩ ⟨-4,-47⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_77 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-638976) (-835584) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,44⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,-16⟩ 3)) (.leaf ⟨128,0⟩ ⟨-8,-95⟩ ⟨0,0⟩ 4)) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨100,42⟩ 6) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨116,-4⟩ 4)) (.leaf ⟨136,-16⟩ ⟨-24,-97⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_78 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-606208) (-835584) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-622592) (-835584) (32768) (16384) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX2 t_76 t_79
private theorem c_80 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-622592) (-835584) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .splitY2 t_75 t_80
private theorem c_81 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-622592) (-835584) (32768) (16384) t_81 = true := combine_splitY2 (by decide) c_75 c_80
private def t_82 : TwoVarTree := (.splitX3 (.leaf ⟨208,16⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨-4,-25⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨-1,-6⟩ ⟨0,0⟩ 5)) (.leaf ⟨64,0⟩ ⟨-2,-13⟩ ⟨0,0⟩ 4)))
private theorem c_82 : checkTwoVarTree false (294912) (950272) (32768) (32768) (-622592) (-802816) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.leaf ⟨186,2⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨112,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨112,16⟩ 6)) (.leaf ⟨128,0⟩ ⟨-4,-65⟩ ⟨0,0⟩ 5)))
private theorem c_83 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-638976) (-811008) (16384) (8192) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-4,-43⟩ ⟨0,0⟩ 3) (.leaf ⟨104,0⟩ ⟨-2,-43⟩ ⟨0,0⟩ 7)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨112,16⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨108,12⟩ 5)) (.leaf ⟨112,28⟩ ⟨6,-67⟩ ⟨0,0⟩ 3)))
private theorem c_84 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-638976) (-794624) (16384) (8192) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-638976) (-802816) (16384) (16384) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-4,-45⟩ ⟨0,0⟩ 3) (.leaf ⟨52,8⟩ ⟨-1,-22⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨110,36⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨110,16⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨120,-14⟩ 4)) (.leaf ⟨64,12⟩ ⟨2,-35⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_86 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-606208) (-802816) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree false (360448) (950272) (32768) (32768) (-622592) (-802816) (32768) (16384) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX2 t_82 t_87
private theorem c_88 : checkTwoVarTree false (327680) (950272) (65536) (32768) (-622592) (-802816) (32768) (16384) t_88 = true := combine_splitX2 (by decide) c_82 c_87
private def t_89 : TwoVarTree := (.splitX3 (.leaf ⟨154,8⟩ ⟨0,0⟩ ⟨1,-1⟩ 7) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨216,-20⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨112,8⟩ 5) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨102,34⟩ 5))) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨112,-12⟩ 4) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨112,4⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,-10⟩ 5) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,12⟩ 7))) .skip)))
private theorem c_89 : checkTwoVarTree false (294912) (1015808) (32768) (32768) (-622592) (-802816) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨110,8⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,-8⟩ 6)) (.leaf ⟨64,0⟩ ⟨-4,-47⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 5) (.leaf ⟨64,-4⟩ ⟨-10,-49⟩ ⟨0,0⟩ 5)))
private theorem c_90 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-638976) (-802816) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,28⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,2⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,-12⟩ 3)) (.leaf ⟨-13,168⟩ ⟨112,-4⟩ ⟨0,0⟩ 8)) (.leaf ⟨-8,87⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_91 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-606208) (-802816) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree false (360448) (999424) (32768) (16384) (-622592) (-802816) (32768) (16384) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree false (360448) (1032192) (32768) (16384) (-622592) (-802816) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (360448) (1015808) (32768) (32768) (-622592) (-802816) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_89 t_94
private theorem c_95 : checkTwoVarTree false (327680) (1015808) (65536) (32768) (-622592) (-802816) (32768) (16384) t_95 = true := combine_splitX2 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitY2 t_88 t_95
private theorem c_96 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-622592) (-802816) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_88 c_95
private def t_97 : TwoVarTree := .splitY3 t_81 t_96
private theorem c_97 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-622592) (-819200) (32768) (32768) t_97 = true := combine_splitY3 (by decide) c_81 c_96
private def t_98 : TwoVarTree := (.splitY2 (.leaf ⟨218,-54⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨218,-36⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) .skip) (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 2)) (.leaf ⟨-13,158⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-8,-101⟩ ⟨0,0⟩ 4)) .skip)))
private theorem c_98 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-557056) (-819200) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree false (327680) (983040) (65536) (65536) (-589824) (-819200) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨152,-16⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨48,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨184,2⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,20⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,-12⟩ 4))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨140,0⟩ ⟨-1,-96⟩ ⟨0,0⟩ 5))))
private theorem c_100 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-638976) (-835584) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 5))
private theorem c_101 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-606208) (-835584) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-622592) (-835584) (32768) (16384) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨164,-4⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨46,2⟩ ⟨0,-21⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨98,-28⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨96,-28⟩ 5))) (.splitX2 (.leaf ⟨46,0⟩ ⟨0,-21⟩ ⟨0,0⟩ 5) (.leaf ⟨32,3⟩ ⟨1,-17⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨1,-43⟩ ⟨0,0⟩ 3))
private theorem c_103 : checkTwoVarTree false (425984) (933888) (32768) (16384) (-622592) (-802816) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 4) (.splitX3 (.splitY3 (.leaf ⟨34,3⟩ ⟨1,-24⟩ ⟨0,0⟩ 6) (.leaf ⟨142,2⟩ ⟨4,-99⟩ ⟨0,0⟩ 3)) (.leaf ⟨-14,71⟩ ⟨48,8⟩ ⟨0,0⟩ 2)))
private theorem c_104 : checkTwoVarTree false (425984) (966656) (32768) (16384) (-622592) (-802816) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-622592) (-802816) (32768) (16384) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY3 t_102 t_105
private theorem c_106 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-622592) (-819200) (32768) (32768) t_106 = true := combine_splitY3 (by decide) c_102 c_105
private def t_107 : TwoVarTree := (.leaf ⟨202,-48⟩ ⟨0,0⟩ ⟨1,-1⟩ 4)
private theorem c_107 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-557056) (-819200) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree false (425984) (950272) (32768) (32768) (-589824) (-819200) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨7,-64⟩ ⟨0,0⟩ 5) (.leaf ⟨188,-12⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨7,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨39,211⟩ ⟨128,14⟩ ⟨0,-1⟩ 3))) (.leaf ⟨128,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.splitX2 (.leaf ⟨63,6⟩ ⟨4,-34⟩ ⟨0,0⟩ 5) (.leaf ⟨3,158⟩ ⟨96,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_109 : checkTwoVarTree false (491520) (950272) (32768) (32768) (-589824) (-819200) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (458752) (950272) (65536) (32768) (-589824) (-819200) (65536) (32768) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .skip
private theorem c_111 : checkTwoVarTree false (458752) (1015808) (65536) (32768) (-589824) (-819200) (65536) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree false (458752) (983040) (65536) (65536) (-589824) (-819200) (65536) (32768) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitX2 t_99 t_112
private theorem c_113 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-589824) (-819200) (65536) (32768) t_113 = true := combine_splitX2 (by decide) c_99 c_112
private def t_114 : TwoVarTree := .splitY3 t_74 t_113
private theorem c_114 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-589824) (-851968) (65536) (65536) t_114 = true := combine_splitY3 (by decide) c_74 c_113
private def t_115 : TwoVarTree := .splitY2 t_65 t_114
private theorem c_115 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-589824) (-851968) (65536) (65536) t_115 = true := combine_splitY2 (by decide) c_65 c_114
private def t_116 : TwoVarTree := .splitX3 t_44 t_115
private theorem c_116 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-655360) (-851968) (131072) (65536) t_116 = true := combine_splitX3 (by decide) c_44 c_115
private def t_117 : TwoVarTree := .splitX2 t_11 t_116
private theorem c_117 : checkTwoVarTree false (262144) (917504) (262144) (131072) (-655360) (-851968) (131072) (65536) t_117 = true := combine_splitX2 (by decide) c_11 c_116
private def t_118 : TwoVarTree := .splitY3 t_2 t_117
private theorem c_118 : checkTwoVarTree false (262144) (917504) (262144) (131072) (-655360) (-917504) (131072) (131072) t_118 = true := combine_splitY3 (by decide) c_2 c_117
private def t_119 : TwoVarTree := .splitY2 t_1 t_118
private theorem c_119 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-655360) (-917504) (131072) (131072) t_119 = true := combine_splitY2 (by decide) c_1 c_118
private def t_120 : TwoVarTree := .splitX3 t_0 t_119
private theorem c_120 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-786432) (-917504) (262144) (131072) t_120 = true := combine_splitX3 (by decide) c_0 c_119

def s2_tree_78 : TwoVarTree := t_120
theorem s2_cert_78 : checkTwoVarTree false (262144) (786432) (262144) (262144) (-786432) (-917504) (262144) (131072) s2_tree_78 = true := c_120

end DualSmale
