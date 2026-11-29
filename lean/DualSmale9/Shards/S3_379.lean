import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨34,63⟩ ⟨0,0⟩ ⟨48,0⟩ 1) (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.leaf ⟨32,45⟩ ⟨0,0⟩ ⟨144,-4⟩ 2) (.leaf ⟨16,19⟩ ⟨0,0⟩ ⟨84,-8⟩ 2)))
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (557056) (671744) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨11,-47⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨128,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 2)) (.leaf ⟨32,37⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (360448) (819200) (32768) (32768) (557056) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (327680) (819200) (65536) (32768) (557056) (671744) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨3,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨9,72⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨10,89⟩ ⟨156,16⟩ ⟨0,0⟩ 8)) (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨18,21⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leaf ⟨14,55⟩ ⟨132,-14⟩ ⟨0,0⟩ 4)))))
private theorem c_3 : checkTwoVarTree true (294912) (884736) (32768) (32768) (557056) (671744) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨17,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨15,28⟩ ⟨108,-14⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨64,2⟩ ⟨55,-207⟩ ⟨0,0⟩ 5) (.leaf ⟨7,26⟩ ⟨102,16⟩ ⟨0,0⟩ 3)))
private theorem c_4 : checkTwoVarTree true (360448) (884736) (32768) (32768) (557056) (671744) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (327680) (884736) (65536) (32768) (557056) (671744) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (327680) (851968) (65536) (65536) (557056) (671744) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨15,19⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨17,26⟩ ⟨0,0⟩ ⟨136,0⟩ 6)) (.splitY3 (.leaf ⟨18,21⟩ ⟨0,0⟩ ⟨112,-8⟩ 3) (.leafQ3 3)))
private theorem c_7 : checkTwoVarTree true (294912) (819200) (32768) (32768) (557056) (704512) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨15,27⟩ ⟨18,-3⟩ ⟨76,4⟩ 2) (.splitX2 (.leafQ3 2) (.leaf ⟨16,43⟩ ⟨154,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨17,38⟩ ⟨0,0⟩ ⟨148,16⟩ 2) (.leaf ⟨17,26⟩ ⟨0,0⟩ ⟨128,2⟩ 3))) (.splitY3 (.leaf ⟨18,37⟩ ⟨0,0⟩ ⟨144,24⟩ 4) (.splitY2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_8 : checkTwoVarTree true (360448) (819200) (32768) (32768) (557056) (704512) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (327680) (819200) (65536) (32768) (557056) (704512) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨17,21⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leaf ⟨11,18⟩ ⟨77,-26⟩ ⟨0,0⟩ 5))))
private theorem c_10 : checkTwoVarTree true (294912) (884736) (32768) (32768) (540672) (704512) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_11 : checkTwoVarTree true (294912) (884736) (32768) (32768) (573440) (704512) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (294912) (884736) (32768) (32768) (557056) (704512) (32768) (16384) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨12,43⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨8,25⟩ ⟨108,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨6,25⟩ ⟨124,16⟩ ⟨0,0⟩ 3) (.leaf ⟨3,7⟩ ⟨34,-1⟩ ⟨0,0⟩ 2)))
private theorem c_13 : checkTwoVarTree true (360448) (884736) (32768) (32768) (540672) (704512) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leaf ⟨11,28⟩ ⟨110,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨4,13⟩ ⟨56,4⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨4,13⟩ ⟨64,6⟩ ⟨0,0⟩ 3))))
private theorem c_14 : checkTwoVarTree true (360448) (884736) (32768) (32768) (573440) (704512) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (360448) (884736) (32768) (32768) (557056) (704512) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (327680) (884736) (65536) (32768) (557056) (704512) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitY2 t_9 t_16
private theorem c_17 : checkTwoVarTree true (327680) (851968) (65536) (65536) (557056) (704512) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitY3 t_6 t_17
private theorem c_18 : checkTwoVarTree true (327680) (851968) (65536) (65536) (557056) (688128) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_6 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨34,35⟩ ⟨8,-5⟩ ⟨146,-16⟩ 4) (.leaf ⟨19,21⟩ ⟨0,0⟩ ⟨104,-8⟩ 2)) (.splitY3 (.leafQ3 3) .skip)) (.splitX3 (.splitY3 (.leaf ⟨34,37⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨19,37⟩ ⟨0,0⟩ ⟨132,24⟩ 3)) (.splitY3 (.leaf ⟨35,36⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨20,21⟩ ⟨0,0⟩ ⟨104,0⟩ 3))))
private theorem c_19 : checkTwoVarTree true (327680) (819200) (65536) (32768) (622592) (671744) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨19,20⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_20 : checkTwoVarTree true (294912) (884736) (32768) (32768) (622592) (671744) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨6,21⟩ ⟨60,4⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨12,59⟩ ⟨142,4⟩ ⟨0,0⟩ 4) (.leaf ⟨14,45⟩ ⟨154,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨19,21⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leafQ3 2) (.leaf ⟨8,41⟩ ⟨148,16⟩ ⟨0,0⟩ 3))))
private theorem c_21 : checkTwoVarTree true (360448) (884736) (32768) (32768) (606208) (671744) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨5,7⟩ ⟨0,0⟩ ⟨30,2⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 6)))
private theorem c_22 : checkTwoVarTree true (360448) (884736) (32768) (32768) (638976) (671744) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (360448) (884736) (32768) (32768) (622592) (671744) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (327680) (884736) (65536) (32768) (622592) (671744) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (671744) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨19,25⟩ ⟨0,0⟩ ⟨116,0⟩ 4) (.leafQ3 5)) (.splitY3 (.leafQ3 3) .skip)))
private theorem c_26 : checkTwoVarTree true (327680) (819200) (65536) (32768) (622592) (704512) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_27 : checkTwoVarTree true (294912) (884736) (32768) (32768) (622592) (704512) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_28 : checkTwoVarTree true (360448) (884736) (32768) (32768) (622592) (704512) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (327680) (884736) (65536) (32768) (622592) (704512) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (704512) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (688128) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitX3 t_18 t_31
private theorem c_32 : checkTwoVarTree true (327680) (851968) (65536) (65536) (589824) (688128) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_18 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨76,-16⟩ ⟨34,-171⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨23,60⟩ ⟨138,4⟩ ⟨0,0⟩ 3) (.leaf ⟨32,45⟩ ⟨12,-2⟩ ⟨132,2⟩ 2))) (.splitX2 (.leaf ⟨18,43⟩ ⟨138,0⟩ ⟨0,0⟩ 3) (.leaf ⟨25,46⟩ ⟨144,-8⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨80,4⟩ ⟨91,-151⟩ ⟨0,0⟩ 2) (.leaf ⟨27,50⟩ ⟨140,4⟩ ⟨0,0⟩ 2)))
private theorem c_33 : checkTwoVarTree true (458752) (819200) (65536) (32768) (557056) (671744) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨80,0⟩ ⟨66,-157⟩ ⟨27,-42⟩ 2) (.leaf ⟨12,23⟩ ⟨80,-4⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨30,43⟩ ⟨45,-7⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 4) (.leaf ⟨7,13⟩ ⟨51,0⟩ ⟨0,0⟩ 1))))
private theorem c_34 : checkTwoVarTree true (425984) (819200) (32768) (32768) (540672) (704512) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨16,19⟩ ⟨10,-3⟩ ⟨64,-4⟩ 2) (.splitX2 (.leafQ3 3) (.leaf ⟨7,21⟩ ⟨68,8⟩ ⟨0,0⟩ 1))) (.splitY2 (.leaf ⟨9,11⟩ ⟨0,0⟩ ⟨48,-4⟩ 2) (.leaf ⟨9,11⟩ ⟨0,0⟩ ⟨56,0⟩ 3)))
private theorem c_35 : checkTwoVarTree true (425984) (819200) (32768) (32768) (573440) (704512) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (425984) (819200) (32768) (32768) (557056) (704512) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨27,48⟩ ⟨148,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨27,52⟩ ⟨146,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 4) (.leaf ⟨16,33⟩ ⟨104,8⟩ ⟨0,0⟩ 1)))) (.splitX2 (.leaf ⟨15,26⟩ ⟨102,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,17⟩ ⟨58,4⟩ ⟨0,0⟩ 1)))
private theorem c_37 : checkTwoVarTree true (491520) (819200) (32768) (32768) (557056) (704512) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (458752) (819200) (65536) (32768) (557056) (704512) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_33 t_38
private theorem c_39 : checkTwoVarTree true (458752) (819200) (65536) (32768) (557056) (688128) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_33 c_38
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨5,12⟩ ⟨52,4⟩ ⟨0,0⟩ 4) (.leaf ⟨9,25⟩ ⟨108,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨14,27⟩ ⟨112,-4⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨13,28⟩ ⟨132,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,14⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨15,27⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨15,28⟩ ⟨116,0⟩ ⟨0,0⟩ 2)))
private theorem c_40 : checkTwoVarTree true (458752) (884736) (65536) (32768) (557056) (688128) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (458752) (851968) (65536) (65536) (557056) (688128) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨33,40⟩ ⟨0,0⟩ ⟨132,0⟩ 2) (.splitY2 (.leaf ⟨33,41⟩ ⟨15,-4⟩ ⟨128,-4⟩ 2) (.leaf ⟨34,41⟩ ⟨35,-9⟩ ⟨128,0⟩ 2))) (.splitY3 (.leaf ⟨35,36⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY2 (.leaf ⟨35,37⟩ ⟨13,-5⟩ ⟨136,-8⟩ 2) (.leaf ⟨20,37⟩ ⟨6,0⟩ ⟨128,32⟩ 2))))
private theorem c_42 : checkTwoVarTree true (425984) (819200) (32768) (32768) (622592) (671744) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨33,41⟩ ⟨34,-6⟩ ⟨90,0⟩ 4) (.leaf ⟨15,42⟩ ⟨112,18⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨35,36⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY2 (.leaf ⟨35,41⟩ ⟨19,-4⟩ ⟨120,0⟩ 2) (.splitX2 (.leafQ3 3) (.leaf ⟨16,41⟩ ⟨116,16⟩ ⟨0,0⟩ 1)))))
private theorem c_43 : checkTwoVarTree true (491520) (819200) (32768) (32768) (622592) (671744) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (458752) (819200) (65536) (32768) (622592) (671744) (32768) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨15,28⟩ ⟨104,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨14,35⟩ ⟨116,8⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX2 (.leafQ3 3) (.leaf ⟨5,20⟩ ⟨60,12⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_45 : checkTwoVarTree true (425984) (868352) (32768) (16384) (622592) (671744) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨8,25⟩ ⟨96,0⟩ ⟨0,0⟩ 5) (.leaf ⟨7,25⟩ ⟨102,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,14⟩ ⟨57,0⟩ ⟨0,0⟩ 3))
private theorem c_46 : checkTwoVarTree true (425984) (901120) (32768) (16384) (622592) (671744) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (425984) (884736) (32768) (32768) (622592) (671744) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,27⟩ ⟨98,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,13⟩ ⟨45,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨15,28⟩ ⟨104,0⟩ ⟨0,0⟩ 2))
private theorem c_48 : checkTwoVarTree true (491520) (884736) (32768) (32768) (622592) (671744) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (458752) (884736) (65536) (32768) (622592) (671744) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_44 t_49
private theorem c_50 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (671744) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨19,37⟩ ⟨0,0⟩ ⟨128,24⟩ 2) (.leaf ⟨19,37⟩ ⟨16,0⟩ ⟨128,32⟩ 3)) (.splitY2 (.leafQ3 4) (.leaf ⟨19,22⟩ ⟨0,0⟩ ⟨116,0⟩ 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 .skip (.leafQ3 3))))
private theorem c_51 : checkTwoVarTree true (425984) (819200) (32768) (32768) (622592) (704512) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨33,38⟩ ⟨15,-3⟩ ⟨128,0⟩ 2) (.leaf ⟨15,42⟩ ⟨132,20⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨19,38⟩ ⟨4,0⟩ ⟨128,28⟩ 3) (.splitX2 (.leafQ3 3) (.leaf ⟨8,13⟩ ⟨50,0⟩ ⟨0,0⟩ 1))))
private theorem c_52 : checkTwoVarTree true (491520) (819200) (32768) (32768) (606208) (704512) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨20,37⟩ ⟨8,0⟩ ⟨112,24⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 4))) (.splitY2 (.leaf ⟨10,11⟩ ⟨0,0⟩ ⟨50,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_53 : checkTwoVarTree true (491520) (819200) (32768) (32768) (638976) (704512) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (491520) (819200) (32768) (32768) (622592) (704512) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (458752) (819200) (65536) (32768) (622592) (704512) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨14,27⟩ ⟨110,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,28⟩ ⟨124,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨13,28⟩ ⟨138,0⟩ ⟨0,0⟩ 4)))
private theorem c_56 : checkTwoVarTree true (425984) (884736) (32768) (32768) (606208) (704512) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨14,27⟩ ⟨124,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_57 : checkTwoVarTree true (425984) (884736) (32768) (32768) (638976) (704512) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (425984) (884736) (32768) (32768) (622592) (704512) (32768) (16384) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨15,27⟩ ⟨110,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨15,26⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3)))) (.splitX2 (.leaf ⟨15,27⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨16,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree true (491520) (884736) (32768) (32768) (622592) (704512) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (458752) (884736) (65536) (32768) (622592) (704512) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (704512) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := .splitY3 t_50 t_61
private theorem c_62 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (688128) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_50 c_61
private def t_63 : TwoVarTree := .splitX3 t_41 t_62
private theorem c_63 : checkTwoVarTree true (458752) (851968) (65536) (65536) (589824) (688128) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_41 c_62
private def t_64 : TwoVarTree := .splitX2 t_32 t_63
private theorem c_64 : checkTwoVarTree true (393216) (851968) (131072) (65536) (589824) (688128) (65536) (32768) t_64 = true := combine_splitX2 (by decide) c_32 c_63
private def t_65 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨64,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 2) (.leaf ⟨11,35⟩ ⟨108,-12⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨8,45⟩ ⟨142,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨3,13⟩ ⟨58,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨6,45⟩ ⟨148,4⟩ ⟨0,0⟩ 3)) (.leafQ3 4))))
private theorem c_65 : checkTwoVarTree true (294912) (933888) (32768) (16384) (557056) (688128) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,-8⟩ ⟨-7,-176⟩ ⟨0,0⟩ 2) (.leaf ⟨7,46⟩ ⟨144,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,42⟩ ⟨136,8⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,27⟩ ⟨108,-2⟩ ⟨0,0⟩ 6))
private theorem c_66 : checkTwoVarTree true (294912) (966656) (32768) (16384) (557056) (688128) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (294912) (950272) (32768) (32768) (557056) (688128) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨5,26⟩ ⟨104,2⟩ ⟨0,0⟩ 5) (.leaf ⟨7,26⟩ ⟨118,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,27⟩ ⟨140,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨7,27⟩ ⟨152,8⟩ ⟨0,0⟩ 3) (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_68 : checkTwoVarTree true (360448) (950272) (32768) (32768) (557056) (688128) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (327680) (950272) (65536) (32768) (557056) (688128) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨5,28⟩ ⟨114,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨3,14⟩ ⟨74,0⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨5,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_70 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (557056) (688128) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (688128) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨11,57⟩ ⟨128,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨15,47⟩ ⟨116,-16⟩ ⟨61,24⟩ 8)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨10,47⟩ ⟨144,-4⟩ ⟨0,0⟩ 3))))
private theorem c_72 : checkTwoVarTree true (294912) (950272) (32768) (32768) (606208) (671744) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_73 : checkTwoVarTree true (294912) (950272) (32768) (32768) (638976) (671744) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (294912) (950272) (32768) (32768) (622592) (671744) (32768) (16384) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨10,45⟩ ⟨136,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨7,26⟩ ⟨108,12⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨7,23⟩ ⟨72,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 2) (.leaf ⟨8,41⟩ ⟨140,16⟩ ⟨0,0⟩ 4)))) (.splitX2 (.leaf ⟨8,47⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨6,27⟩ ⟨114,8⟩ ⟨0,0⟩ 3)))
private theorem c_75 : checkTwoVarTree true (360448) (950272) (32768) (32768) (622592) (671744) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (327680) (950272) (65536) (32768) (622592) (671744) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨5,37⟩ ⟨108,-4⟩ ⟨0,0⟩ 2) (.leafQ3 3)) (.leaf ⟨5,43⟩ ⟨134,8⟩ ⟨0,0⟩ 5)) .skip) (.splitY2 (.leaf ⟨7,28⟩ ⟨128,-8⟩ ⟨0,0⟩ 7) .skip))
private theorem c_77 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (622592) (671744) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (671744) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_79 : checkTwoVarTree true (294912) (950272) (32768) (32768) (622592) (704512) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨7,26⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 2) (.leaf ⟨4,13⟩ ⟨72,8⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨5,27⟩ ⟨120,8⟩ ⟨0,0⟩ 3) (.leaf ⟨4,13⟩ ⟨112,8⟩ ⟨0,0⟩ 2)))
private theorem c_80 : checkTwoVarTree true (360448) (950272) (32768) (32768) (606208) (704512) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leaf ⟨7,27⟩ ⟨124,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_81 : checkTwoVarTree true (360448) (950272) (32768) (32768) (638976) (704512) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (360448) (950272) (32768) (32768) (622592) (704512) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (327680) (950272) (65536) (32768) (622592) (704512) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨5,27⟩ ⟨112,-4⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip))) (.splitY2 (.splitX2 (.leaf ⟨7,27⟩ ⟨128,-4⟩ ⟨0,0⟩ 6) (.leaf ⟨2,7⟩ ⟨43,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_84 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (622592) (704512) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (704512) (32768) (16384) t_85 = true := combine_splitY2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY3 t_78 t_85
private theorem c_86 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (688128) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_78 c_85
private def t_87 : TwoVarTree := .splitX3 t_71 t_86
private theorem c_87 : checkTwoVarTree true (327680) (983040) (65536) (65536) (589824) (688128) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_71 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨3,7⟩ ⟨36,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,26⟩ ⟨112,8⟩ ⟨0,0⟩ 3) (.leaf ⟨9,26⟩ ⟨140,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,26⟩ ⟨132,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,16⟩ ⟨80,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨4,13⟩ ⟨112,8⟩ ⟨0,0⟩ 6) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 3))))
private theorem c_88 : checkTwoVarTree true (425984) (950272) (32768) (32768) (589824) (688128) (65536) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨7,14⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,14⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) .skip)
private theorem c_89 : checkTwoVarTree true (491520) (950272) (32768) (32768) (589824) (688128) (65536) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (458752) (950272) (65536) (32768) (589824) (688128) (65536) (32768) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (589824) (688128) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (458752) (983040) (65536) (65536) (589824) (688128) (65536) (32768) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX2 t_87 t_92
private theorem c_93 : checkTwoVarTree true (393216) (983040) (131072) (65536) (589824) (688128) (65536) (32768) t_93 = true := combine_splitX2 (by decide) c_87 c_92
private def t_94 : TwoVarTree := .splitY2 t_64 t_93
private theorem c_94 : checkTwoVarTree true (393216) (917504) (131072) (131072) (589824) (688128) (65536) (32768) t_94 = true := combine_splitY2 (by decide) c_64 c_93

def s3_tree_379 : TwoVarTree := t_94
theorem s3_cert_379 : checkTwoVarTree true (393216) (917504) (131072) (131072) (589824) (688128) (65536) (32768) s3_tree_379 = true := c_94

end DualSmale
