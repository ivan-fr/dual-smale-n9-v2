import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨80,-4⟩ ⟨0,0⟩ ⟨97,137⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨23,-38⟩ ⟨0,0⟩ ⟨84,-6⟩ 2) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨29,-60⟩ ⟨0,0⟩ ⟨112,-10⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨61,-75⟩ ⟨0,0⟩ ⟨144,16⟩ 3) .skip) .skip))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨73,105⟩ 5) .skip) (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨36,53⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨75,103⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨75,104⟩ 6))) .skip) .skip))) .skip) .skip)
private theorem c_0 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (917504) (-720896) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (851968) (-753664) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨49,-60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) .skip) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip)) (.splitX3 (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨37,52⟩ 5)) .skip))
private theorem c_2 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (851968) (-688128) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip)) .skip)) .skip))
private theorem c_3 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (851968) (-688128) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨70,107⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨73,105⟩ 5)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨70,107⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 8)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.splitY3 .skip (.leaf ⟨32,-53⟩ ⟨0,0⟩ ⟨64,-4⟩ 6)))) .skip)
private theorem c_4 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (851968) (-688128) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (851968) (-688128) (65536) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (851968) (-688128) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (851968) (-688128) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (851968) (-688128) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (851968) (-688128) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨36,-53⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitY3 .skip (.leaf ⟨40,-53⟩ ⟨0,0⟩ ⟨64,4⟩ 4)))) .skip)
private theorem c_10 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (851968) (-688128) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨60,-85⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨42,-53⟩ ⟨0,0⟩ ⟨64,4⟩ 4)) (.splitY3 (.leaf ⟨52,-101⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨71,106⟩ 7)))) .skip)
private theorem c_11 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (851968) (-688128) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (851968) (-688128) (65536) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (851968) (-688128) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 5)) .skip)))
private theorem c_14 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (851968) (-688128) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (851968) (-688128) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨93,-124⟩ ⟨0,0⟩ ⟨128,16⟩ 2) .skip)) .skip) (.splitX2 (.splitY3 (.leaf ⟨16,-25⟩ ⟨0,0⟩ ⟨32,0⟩ 6) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨29,43⟩ 6)) .skip)) .skip)
private theorem c_16 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (851968) (-688128) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (851968) (-688128) (65536) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY2 t_8 t_17
private theorem c_18 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (851968) (-688128) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_8 c_17
private def t_19 : TwoVarTree := .splitY3 t_1 t_18
private theorem c_19 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (851968) (-720896) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_1 c_18
private def t_20 : TwoVarTree := .skip
private theorem c_20 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (983040) (-720896) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (917504) (-720896) (131072) (65536) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (917504) (-720896) (131072) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (917504) (-720896) (131072) (65536) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_0 t_23
private theorem c_24 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-720896) (131072) (65536) t_24 = true := combine_splitY2 (by decide) c_0 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨89,119⟩ 4) (.leaf ⟨6,-7⟩ ⟨0,0⟩ ⟨16,0⟩ 2)) .skip) (.splitX2 (.splitX3 (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨88,103⟩ 4) (.leaf ⟨44,-71⟩ ⟨0,0⟩ ⟨128,-20⟩ 2)) .skip))
private theorem c_25 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (819200) (-638976) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨57,-96⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leaf ⟨51,-71⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨65,-94⟩ ⟨0,0⟩ ⟨128,-4⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨77,106⟩ 3) (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨100,105⟩ 3)) (.splitX3 (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨78,101⟩ 3) .skip)))
private theorem c_26 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (819200) (-606208) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (819200) (-622592) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 .skip (.leaf ⟨80,8⟩ ⟨0,0⟩ ⟨110,121⟩ 5))
private theorem c_28 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (884736) (-622592) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (851968) (-622592) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (851968) (-622592) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (851968) (-622592) (65536) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨39,51⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨78,101⟩ 5)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨77,102⟩ 6) (.splitX3 (.leaf ⟨69,-99⟩ ⟨0,0⟩ ⟨128,-4⟩ 3) (.leaf ⟨49,-67⟩ ⟨0,0⟩ ⟨112,-8⟩ 2)))) .skip)
private theorem c_32 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (819200) (-638976) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨77,102⟩ 7) (.splitX3 (.leaf ⟨128,4⟩ ⟨0,0⟩ ⟨74,105⟩ 3) (.leaf ⟨59,-82⟩ ⟨0,0⟩ ⟨128,-8⟩ 2))))
private theorem c_33 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (819200) (-638976) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨81,-99⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨65,-82⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,-40⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨116,-40⟩ ⟨0,0⟩ 5))))
private theorem c_34 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (819200) (-638976) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (819200) (-638976) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX3 (.leaf ⟨45,-49⟩ ⟨0,0⟩ ⟨64,8⟩ 3) .skip)
private theorem c_36 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (819200) (-638976) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (819200) (-638976) (32768) (16384) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY2 t_32 t_37
private theorem c_38 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (819200) (-638976) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_32 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨66,-85⟩ ⟨0,0⟩ ⟨128,-6⟩ 2)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-28⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨124,-6⟩ ⟨0,0⟩ ⟨69,92⟩ 2) (.leaf ⟨35,-42⟩ ⟨0,0⟩ ⟨64,4⟩ 2)))
private theorem c_39 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (819200) (-606208) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨148,4⟩ ⟨0,0⟩ ⟨69,109⟩ 2) (.leaf ⟨55,-105⟩ ⟨0,0⟩ ⟨128,-24⟩ 2)))
private theorem c_40 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (819200) (-606208) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (819200) (-606208) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX3 (.leaf ⟨64,-4⟩ ⟨0,0⟩ ⟨35,44⟩ 2) .skip)
private theorem c_42 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (819200) (-606208) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (819200) (-606208) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨120,-12⟩ ⟨0,0⟩ ⟨83,98⟩ 2)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨41,49⟩ 2))))
private theorem c_44 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (819200) (-606208) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨73,-105⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.leaf ⟨-1,1⟩ ⟨120,-40⟩ ⟨0,0⟩ 7)))
private theorem c_45 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (819200) (-606208) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (819200) (-606208) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX3 (.leaf ⟨71,-126⟩ ⟨0,0⟩ ⟨112,-8⟩ 2) (.leaf ⟨39,-52⟩ ⟨0,0⟩ ⟨64,-2⟩ 2))
private theorem c_47 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (819200) (-606208) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (819200) (-606208) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (819200) (-606208) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitY3 t_38 t_49
private theorem c_50 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (819200) (-622592) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_38 c_49
private def t_51 : TwoVarTree := (.splitY3 .skip (.leaf ⟨96,2⟩ ⟨0,0⟩ ⟨109,106⟩ 5))
private theorem c_51 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (884736) (-622592) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (851968) (-622592) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (851968) (-622592) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (851968) (-622592) (65536) (32768) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_31 t_54
private theorem c_55 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (851968) (-622592) (65536) (32768) t_55 = true := combine_splitY2 (by decide) c_31 c_54
private def t_56 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨79,97⟩ 2) (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨94,95⟩ 2)) (.splitX3 (.leaf ⟨83,-115⟩ ⟨0,0⟩ ⟨128,-8⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,64⟩ 2) (.leaf ⟨77,-94⟩ ⟨0,0⟩ ⟨128,-8⟩ 2)) (.splitX3 (.leaf ⟨49,-65⟩ ⟨0,0⟩ ⟨64,-4⟩ 2) (.leaf ⟨82,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 2)))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨28,31⟩ 3))
private theorem c_56 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (819200) (-557056) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨94,87⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨96,85⟩ 3))
private theorem c_57 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (884736) (-557056) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (851968) (-557056) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (851968) (-557056) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (851968) (-557056) (65536) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨52,65⟩ 2) (.leaf ⟨95,-94⟩ ⟨0,0⟩ ⟨128,6⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨50,59⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨50,59⟩ 3)) (.leaf ⟨124,2⟩ ⟨0,0⟩ ⟨57,63⟩ 4))
private theorem c_61 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (819200) (-557056) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨52,0⟩ ⟨0,0⟩ ⟨25,30⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨25,30⟩ 3) (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_62 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (819200) (-557056) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_63 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (819200) (-557056) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (819200) (-557056) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,60⟩ 4) (.leaf ⟨44,4⟩ ⟨0,0⟩ ⟨17,19⟩ 3))
private theorem c_65 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (819200) (-557056) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (819200) (-557056) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_61 t_66
private theorem c_67 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (819200) (-557056) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_61 c_66
private def t_68 : TwoVarTree := (.splitY3 (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨113,88⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨95,86⟩ 4))
private theorem c_68 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (884736) (-557056) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (851968) (-557056) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_70 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (851968) (-557056) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (851968) (-557056) (65536) (32768) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_60 t_71
private theorem c_72 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (851968) (-557056) (65536) (32768) t_72 = true := combine_splitY2 (by decide) c_60 c_71
private def t_73 : TwoVarTree := .splitY3 t_55 t_72
private theorem c_73 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (851968) (-589824) (65536) (65536) t_73 = true := combine_splitY3 (by decide) c_55 c_72
private def t_74 : TwoVarTree := .skip
private theorem c_74 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (983040) (-589824) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (917504) (-589824) (131072) (65536) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .skip
private theorem c_76 : checkTwoVarTree false (-655360) (131072) (131072) (131072) (917504) (-589824) (131072) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (917504) (-589824) (131072) (65536) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨88,93⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨93,88⟩ 8))))
private theorem c_78 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (851968) (-589824) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨88,93⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨83,79⟩ 4))))
private theorem c_79 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (851968) (-589824) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (851968) (-589824) (65536) (65536) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨103,-106⟩ ⟨0,0⟩ ⟨128,20⟩ 3) (.leaf ⟨65,-97⟩ ⟨0,0⟩ ⟨128,-16⟩ 2)) (.splitX3 (.leaf ⟨56,-4⟩ ⟨0,0⟩ ⟨23,31⟩ 2) (.leaf ⟨126,-4⟩ ⟨0,0⟩ ⟨71,85⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨89,92⟩ 3))
private theorem c_81 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (851968) (-622592) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨53,61⟩ 6) (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨20,21⟩ 2)) (.splitY3 (.leaf ⟨89,-87⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨98,-111⟩ ⟨0,0⟩ ⟨128,-14⟩ 3)))
private theorem c_82 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (851968) (-557056) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (851968) (-589824) (65536) (65536) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_80 t_83
private theorem c_84 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (851968) (-589824) (65536) (65536) t_84 = true := combine_splitX2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,1⟩ 5))))
private theorem c_85 : checkTwoVarTree false (-1015808) (344064) (32768) (16384) (851968) (-589824) (65536) (65536) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) .skip)) .skip))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,1⟩ 3))))
private theorem c_86 : checkTwoVarTree false (-1015808) (376832) (32768) (16384) (851968) (-589824) (65536) (65536) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (851968) (-589824) (65536) (65536) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨86,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨100,40⟩ ⟨-1,-1⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨79,101⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,58⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨90,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨114,40⟩ ⟨-1,-1⟩ 6)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,58⟩ 3)))
private theorem c_88 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (819200) (-622592) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨63,86⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,58⟩ 3))
private theorem c_89 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (819200) (-622592) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (819200) (-622592) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.leaf ⟨63,-87⟩ ⟨0,0⟩ ⟨136,-24⟩ 7)
private theorem c_91 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (884736) (-622592) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (851968) (-622592) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨32,37⟩ 3) (.leaf ⟨68,1⟩ ⟨0,0⟩ ⟨43,40⟩ 7))
private theorem c_93 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (851968) (-557056) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (851968) (-589824) (65536) (65536) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,58⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨63,86⟩ 8) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,58⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨61,89⟩ 2) .skip) (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨45,59⟩ 7)))) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨100,93⟩ 6))
private theorem c_95 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (851968) (-622592) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨16,19⟩ 3) (.leaf ⟨36,0⟩ ⟨0,0⟩ ⟨21,20⟩ 5))
private theorem c_96 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (851968) (-557056) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (851968) (-589824) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitY2 t_94 t_97
private theorem c_98 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (851968) (-589824) (65536) (65536) t_98 = true := combine_splitY2 (by decide) c_94 c_97
private def t_99 : TwoVarTree := .splitX2 t_87 t_98
private theorem c_99 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (851968) (-589824) (65536) (65536) t_99 = true := combine_splitX2 (by decide) c_87 c_98
private def t_100 : TwoVarTree := .splitY2 t_84 t_99
private theorem c_100 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (851968) (-589824) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_84 c_99
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨23,29⟩ 5)) .skip)) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip))
private theorem c_101 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (851968) (-589824) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (851968) (-589824) (65536) (65536) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .skip
private theorem c_103 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (851968) (-589824) (65536) (65536) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨148,-2⟩ ⟨0,0⟩ ⟨61,90⟩ 2) (.leaf ⟨140,2⟩ ⟨0,0⟩ ⟨80,101⟩ 2)) (.leaf ⟨114,-10⟩ ⟨0,0⟩ ⟨45,59⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨118,8⟩ ⟨0,0⟩ ⟨40,75⟩ 2) (.leaf ⟨59,1⟩ ⟨0,0⟩ ⟨32,42⟩ 2)) (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨45,59⟩ 5))))
private theorem c_104 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (819200) (-622592) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.leaf ⟨39,-40⟩ ⟨0,0⟩ ⟨64,0⟩ 5)
private theorem c_105 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (884736) (-622592) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (851968) (-622592) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨16,19⟩ 4) (.leaf ⟨136,24⟩ ⟨0,0⟩ ⟨68,81⟩ 5))
private theorem c_107 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (851968) (-557056) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY3 t_106 t_107
private theorem c_108 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (851968) (-589824) (65536) (65536) t_108 = true := combine_splitY3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨138,-2⟩ ⟨0,0⟩ ⟨63,87⟩ 7) (.leaf ⟨120,-12⟩ ⟨0,0⟩ ⟨45,59⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨124,44⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨112,42⟩ ⟨-1,-1⟩ 5)) (.leaf ⟨126,0⟩ ⟨0,0⟩ ⟨45,59⟩ 4)))) (.leaf ⟨37,-48⟩ ⟨0,0⟩ ⟨64,0⟩ 4))
private theorem c_109 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (851968) (-622592) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨16,19⟩ 4) (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨55,53⟩ 4))
private theorem c_110 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (851968) (-557056) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY3 t_109 t_110
private theorem c_111 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (851968) (-589824) (65536) (65536) t_111 = true := combine_splitY3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY2 t_108 t_111
private theorem c_112 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (851968) (-589824) (65536) (65536) t_112 = true := combine_splitY2 (by decide) c_108 c_111
private def t_113 : TwoVarTree := .splitX2 t_103 t_112
private theorem c_113 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (851968) (-589824) (65536) (65536) t_113 = true := combine_splitX2 (by decide) c_103 c_112
private def t_114 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,60⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨43,47⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨86,95⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_114 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (851968) (-589824) (65536) (65536) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY2 t_113 t_114
private theorem c_115 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (851968) (-589824) (65536) (65536) t_115 = true := combine_splitY2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨104,-8⟩ ⟨0,0⟩ ⟨41,59⟩ 3) .skip) (.splitX3 (.leaf ⟨46,0⟩ ⟨0,0⟩ ⟨14,19⟩ 2) (.leaf ⟨110,-2⟩ ⟨0,0⟩ ⟨47,57⟩ 2))) .skip) (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,58⟩ 3) (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨23,30⟩ 6)) (.splitY3 .skip (.leaf ⟨112,-151⟩ ⟨0,0⟩ ⟨96,0⟩ 5)))) (.splitY2 .skip (.splitX2 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨87,94⟩ 5) .skip)))
private theorem c_116 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (851968) (-622592) (65536) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨56,53⟩ 4) (.leaf ⟨66,0⟩ ⟨0,0⟩ ⟨28,27⟩ 5)))
private theorem c_117 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (851968) (-557056) (65536) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY3 t_116 t_117
private theorem c_118 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (851968) (-589824) (65536) (65536) t_118 = true := combine_splitY3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitX2 t_115 t_118
private theorem c_119 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (851968) (-589824) (65536) (65536) t_119 = true := combine_splitX2 (by decide) c_115 c_118
private def t_120 : TwoVarTree := .splitY2 t_102 t_119
private theorem c_120 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (851968) (-589824) (65536) (65536) t_120 = true := combine_splitY2 (by decide) c_102 c_119
private def t_121 : TwoVarTree := .skip
private theorem c_121 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (983040) (-589824) (65536) (65536) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (917504) (-589824) (131072) (65536) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,21⟩ 2) .skip)) .skip)) .skip)
private theorem c_123 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (917504) (-589824) (131072) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (917504) (-589824) (131072) (65536) t_124 = true := combine_splitX2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitY2 t_77 t_124
private theorem c_125 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-589824) (131072) (65536) t_125 = true := combine_splitY2 (by decide) c_77 c_124
private def t_126 : TwoVarTree := .splitY3 t_24 t_125
private theorem c_126 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-655360) (131072) (131072) t_126 = true := combine_splitY3 (by decide) c_24 c_125

def s2_tree_45 : TwoVarTree := t_126
theorem s2_cert_45 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-655360) (131072) (131072) s2_tree_45 = true := c_126

end DualSmale
