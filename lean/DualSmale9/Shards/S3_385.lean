import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨62,109⟩ ⟨0,0⟩ ⟨84,0⟩ 1) .skip) (.splitX3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨47,-83⟩ 1) (.leaf ⟨81,115⟩ ⟨0,0⟩ ⟨144,-2⟩ 1)))))
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (557056) (688128) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨94,0⟩ ⟨0,0⟩ ⟨35,-44⟩ 2)) (.splitX2 (.splitX3 (.leaf ⟨86,111⟩ ⟨0,0⟩ ⟨128,0⟩ 1) .skip) (.splitX3 (.leaf ⟨130,0⟩ ⟨0,0⟩ ⟨55,-76⟩ 1) (.leaf ⟨96,-16⟩ ⟨0,0⟩ ⟨42,-73⟩ 1)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨68,85⟩ ⟨0,0⟩ ⟨128,-2⟩ 2) .skip))))
private theorem c_1 : checkTwoVarTree true (589824) (589824) (65536) (65536) (622592) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (589824) (589824) (65536) (65536) (589824) (688128) (65536) (32768) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨115,90⟩ ⟨112,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨127,113⟩ ⟨96,0⟩ ⟨0,0⟩ 1)))
private theorem c_3 : checkTwoVarTree true (720896) (589824) (65536) (65536) (557056) (688128) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.leaf ⟨23,0⟩ ⟨0,0⟩ ⟨5,-6⟩ 5) (.splitX2 (.splitY2 (.leaf ⟨104,-12⟩ ⟨8,-11⟩ ⟨29,-45⟩ 2) (.leaf ⟨102,99⟩ ⟨112,-2⟩ ⟨0,0⟩ 2)) (.leaf ⟨145,129⟩ ⟨96,0⟩ ⟨0,0⟩ 2)))
private theorem c_4 : checkTwoVarTree true (720896) (589824) (65536) (65536) (622592) (671744) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨112,145⟩ ⟨0,0⟩ ⟨112,0⟩ 1) (.leaf ⟨102,119⟩ ⟨0,0⟩ ⟨112,0⟩ 2)) (.splitX3 (.leaf ⟨128,-12⟩ ⟨38,-37⟩ ⟨0,0⟩ 1) (.leaf ⟨72,-2⟩ ⟨7,-7⟩ ⟨17,-21⟩ 2)))
private theorem c_5 : checkTwoVarTree true (720896) (557056) (65536) (32768) (622592) (704512) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨84,109⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitY3 (.leaf ⟨95,112⟩ ⟨0,0⟩ ⟨128,-2⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨91,-107⟩ 2))) (.splitX3 (.leaf ⟨117,113⟩ ⟨112,4⟩ ⟨0,0⟩ 1) (.leaf ⟨115,105⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_6 : checkTwoVarTree true (720896) (622592) (65536) (32768) (622592) (704512) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (720896) (589824) (65536) (65536) (622592) (704512) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (720896) (589824) (65536) (65536) (622592) (688128) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (720896) (589824) (65536) (65536) (589824) (688128) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitX2 t_2 t_9
private theorem c_10 : checkTwoVarTree true (655360) (589824) (131072) (65536) (589824) (688128) (65536) (32768) t_10 = true := combine_splitX2 (by decide) c_2 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨62,91⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨86,109⟩ ⟨132,0⟩ ⟨0,0⟩ 1))
private theorem c_11 : checkTwoVarTree true (589824) (688128) (65536) (32768) (557056) (671744) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨50,77⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitY3 (.leaf ⟨53,72⟩ ⟨0,0⟩ ⟨128,-4⟩ 1) (.leaf ⟨53,63⟩ ⟨3,-1⟩ ⟨136,-16⟩ 2))) (.splitY2 (.splitX3 (.leaf ⟨58,0⟩ ⟨41,-52⟩ ⟨0,0⟩ 1) (.leaf ⟨57,70⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨57,73⟩ ⟨144,0⟩ ⟨0,0⟩ 2)))
private theorem c_12 : checkTwoVarTree true (589824) (688128) (65536) (32768) (557056) (704512) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (589824) (688128) (65536) (32768) (557056) (688128) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨92,0⟩ ⟨77,-113⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨51,64⟩ ⟨128,-8⟩ ⟨24,-2⟩ 1) (.leaf ⟨32,55⟩ ⟨8,0⟩ ⟨120,8⟩ 4))) (.splitX2 (.leaf ⟨33,55⟩ ⟨144,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨16,21⟩ ⟨56,-2⟩ ⟨0,0⟩ 1))) (.splitY2 (.leaf ⟨94,-24⟩ ⟨68,-147⟩ ⟨0,0⟩ 2) (.leaf ⟨17,25⟩ ⟨56,4⟩ ⟨0,0⟩ 1)))
private theorem c_14 : checkTwoVarTree true (589824) (753664) (65536) (32768) (557056) (688128) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (589824) (720896) (65536) (65536) (557056) (688128) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨28,51⟩ ⟨0,0⟩ ⟨72,8⟩ 2) (.leaf ⟨59,65⟩ ⟨0,0⟩ ⟨128,-4⟩ 2)) (.splitX3 (.leaf ⟨120,-16⟩ ⟨71,-111⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨86,87⟩ ⟨128,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨55,86⟩ ⟨0,0⟩ ⟨128,20⟩ 2))))
private theorem c_16 : checkTwoVarTree true (589824) (688128) (65536) (32768) (622592) (671744) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨51,72⟩ ⟨128,0⟩ ⟨15,1⟩ 3) (.leaf ⟨31,56⟩ ⟨110,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.leaf ⟨59,63⟩ ⟨15,-3⟩ ⟨128,-4⟩ 2) (.leaf ⟨35,61⟩ ⟨20,0⟩ ⟨112,20⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨52,69⟩ ⟨128,2⟩ ⟨11,0⟩ 1) (.leaf ⟨51,67⟩ ⟨120,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨38,67⟩ ⟨128,16⟩ ⟨0,0⟩ 2)))
private theorem c_17 : checkTwoVarTree true (589824) (753664) (65536) (32768) (622592) (671744) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (589824) (720896) (65536) (65536) (622592) (671744) (32768) (16384) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨28,35⟩ ⟨0,0⟩ ⟨72,-2⟩ 1) (.leaf ⟨33,43⟩ ⟨0,0⟩ ⟨104,4⟩ 2)) (.splitY3 (.leaf ⟨51,52⟩ ⟨0,0⟩ ⟨128,-8⟩ 2) .skip)) (.splitX3 (.splitY3 (.leaf ⟨7,9⟩ ⟨0,0⟩ ⟨16,1⟩ 2) (.leaf ⟨56,69⟩ ⟨15,1⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨59,64⟩ ⟨0,0⟩ ⟨128,-6⟩ 2) (.leaf ⟨37,55⟩ ⟨0,0⟩ ⟨116,14⟩ 5))))
private theorem c_19 : checkTwoVarTree true (589824) (688128) (65536) (32768) (622592) (704512) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨33,54⟩ ⟨8,0⟩ ⟨120,8⟩ 3) (.splitY2 (.leaf ⟨33,43⟩ ⟨0,0⟩ ⟨120,-4⟩ 2) (.leaf ⟨33,39⟩ ⟨4,0⟩ ⟨124,-4⟩ 2))) (.splitY3 (.leaf ⟨35,38⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨35,39⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 3)))))
private theorem c_20 : checkTwoVarTree true (557056) (753664) (32768) (32768) (622592) (704512) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨38,65⟩ ⟨136,20⟩ ⟨0,0⟩ 3) (.leaf ⟨38,51⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitY2 (.leaf ⟨51,62⟩ ⟨16,0⟩ ⟨128,0⟩ 2) (.leaf ⟨38,53⟩ ⟨128,4⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨35,47⟩ ⟨0,0⟩ ⟨120,2⟩ 3) (.leaf ⟨38,51⟩ ⟨144,2⟩ ⟨0,0⟩ 6))))
private theorem c_21 : checkTwoVarTree true (622592) (753664) (32768) (32768) (622592) (704512) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (589824) (753664) (65536) (32768) (622592) (704512) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (589824) (720896) (65536) (65536) (622592) (704512) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY3 t_18 t_23
private theorem c_24 : checkTwoVarTree true (589824) (720896) (65536) (65536) (622592) (688128) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitX3 t_15 t_24
private theorem c_25 : checkTwoVarTree true (589824) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_15 c_24
private def t_26 : TwoVarTree := (.splitX3 (.leaf ⟨136,-16⟩ ⟨87,-123⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨126,-16⟩ ⟨75,-104⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨63,83⟩ ⟨128,8⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨63,83⟩ ⟨128,14⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨59,71⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨38,49⟩ ⟨96,8⟩ ⟨0,0⟩ 2))))))
private theorem c_26 : checkTwoVarTree true (688128) (688128) (32768) (32768) (589824) (688128) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨120,109⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨136,0⟩ ⟨102,-95⟩ ⟨0,0⟩ 3)) (.leaf ⟨69,64⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_27 : checkTwoVarTree true (753664) (688128) (32768) (32768) (589824) (688128) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (720896) (688128) (65536) (32768) (589824) (688128) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨63,69⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨41,49⟩ ⟨112,4⟩ ⟨0,0⟩ 2) (.leaf ⟨43,45⟩ ⟨98,0⟩ ⟨0,0⟩ 1))) (.splitX3 (.leaf ⟨19,21⟩ ⟨44,0⟩ ⟨0,0⟩ 1) (.leaf ⟨19,21⟩ ⟨52,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)))
private theorem c_29 : checkTwoVarTree true (720896) (753664) (65536) (32768) (589824) (688128) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (720896) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_25 t_30
private theorem c_31 : checkTwoVarTree true (655360) (720896) (131072) (65536) (589824) (688128) (65536) (32768) t_31 = true := combine_splitX2 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitY2 t_10 t_31
private theorem c_32 : checkTwoVarTree true (655360) (655360) (131072) (131072) (589824) (688128) (65536) (32768) t_32 = true := combine_splitY2 (by decide) c_10 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨25,38⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY3 (.leaf ⟨112,-14⟩ ⟨0,0⟩ ⟨69,-132⟩ 1) (.leaf ⟨96,-10⟩ ⟨0,0⟩ ⟨76,-133⟩ 2))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨25,39⟩ ⟨0,0⟩ ⟨80,0⟩ 2) .skip) .skip)))) .skip)
private theorem c_33 : checkTwoVarTree true (589824) (589824) (65536) (65536) (589824) (753664) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,115⟩ ⟨0,0⟩ ⟨112,-16⟩ 1) (.leaf ⟨106,-32⟩ ⟨0,0⟩ ⟨30,-93⟩ 2)) (.splitY2 (.leaf ⟨64,-2⟩ ⟨21,-19⟩ ⟨6,-9⟩ 2) (.leaf ⟨114,89⟩ ⟨112,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨136,-12⟩ ⟨99,-120⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨95,94⟩ ⟨128,-2⟩ ⟨15,-3⟩ 2) (.leaf ⟨53,84⟩ ⟨0,0⟩ ⟨128,8⟩ 2))) (.leaf ⟨99,105⟩ ⟨144,10⟩ ⟨0,0⟩ 3)))
private theorem c_34 : checkTwoVarTree true (720896) (589824) (65536) (65536) (557056) (737280) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨67,105⟩ ⟨0,0⟩ ⟨128,0⟩ 1) .skip) .skip) (.splitX3 (.leaf ⟨31,56⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitY3 (.leaf ⟨93,142⟩ ⟨0,0⟩ ⟨144,0⟩ 2) (.leaf ⟨128,2⟩ ⟨0,0⟩ ⟨80,-113⟩ 3))))
private theorem c_35 : checkTwoVarTree true (720896) (557056) (65536) (32768) (557056) (770048) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨25,37⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.splitY2 (.leaf ⟨50,79⟩ ⟨0,0⟩ ⟨144,0⟩ 2) (.leaf ⟨30,59⟩ ⟨0,0⟩ ⟨120,16⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨53,70⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨53,70⟩ ⟨15,2⟩ ⟨128,-8⟩ 2)) (.splitY2 (.leaf ⟨36,59⟩ ⟨0,0⟩ ⟨120,12⟩ 2) (.leaf ⟨32,59⟩ ⟨0,0⟩ ⟨128,12⟩ 3))))
private theorem c_36 : checkTwoVarTree true (688128) (622592) (32768) (32768) (557056) (770048) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.leaf ⟨69,69⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨69,57⟩ ⟨112,-4⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨53,75⟩ ⟨0,0⟩ ⟨128,-2⟩ 2) (.leaf ⟨61,51⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_37 : checkTwoVarTree true (753664) (622592) (32768) (32768) (557056) (770048) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (720896) (622592) (65536) (32768) (557056) (770048) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (720896) (589824) (65536) (65536) (557056) (770048) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY3 t_34 t_39
private theorem c_40 : checkTwoVarTree true (720896) (589824) (65536) (65536) (557056) (753664) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_34 c_39
private def t_41 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨65,-109⟩ 3) .skip) (.splitX3 (.leaf ⟨105,111⟩ ⟨0,0⟩ ⟨112,-16⟩ 4) (.splitY3 (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨46,-67⟩ 2) (.leaf ⟨83,113⟩ ⟨0,0⟩ ⟨128,8⟩ 5))))
private theorem c_41 : checkTwoVarTree true (720896) (557056) (65536) (32768) (622592) (737280) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨72,103⟩ ⟨0,0⟩ ⟨144,0⟩ 2) (.leaf ⟨14,17⟩ ⟨0,0⟩ ⟨32,0⟩ 6)) (.splitY3 (.leaf ⟨59,75⟩ ⟨0,0⟩ ⟨128,8⟩ 5) (.splitY2 .skip (.leaf ⟨35,59⟩ ⟨0,0⟩ ⟨112,16⟩ 3))))
private theorem c_42 : checkTwoVarTree true (688128) (622592) (32768) (32768) (622592) (737280) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨33,-2⟩ ⟨22,-22⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨128,-4⟩ ⟨106,-91⟩ ⟨0,0⟩ 2) (.leaf ⟨69,58⟩ ⟨112,-4⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨78,-99⟩ 2) (.leaf ⟨85,72⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨59,92⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.splitX2 (.leaf ⟨59,68⟩ ⟨0,0⟩ ⟨128,-4⟩ 2) (.leaf ⟨79,62⟩ ⟨128,-4⟩ ⟨0,0⟩ 2)))))
private theorem c_43 : checkTwoVarTree true (753664) (622592) (32768) (32768) (622592) (737280) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (720896) (622592) (65536) (32768) (622592) (737280) (32768) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (720896) (589824) (65536) (65536) (622592) (737280) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨40,51⟩ ⟨0,0⟩ ⟨64,-2⟩ 4) (.leaf ⟨56,71⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨59,70⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)))
private theorem c_46 : checkTwoVarTree true (720896) (557056) (65536) (32768) (622592) (770048) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨33,50⟩ ⟨0,0⟩ ⟨104,0⟩ 3)) (.splitY2 .skip (.leaf ⟨33,43⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) .skip)
private theorem c_47 : checkTwoVarTree true (688128) (622592) (32768) (32768) (622592) (770048) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨28,43⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitX2 (.leaf ⟨34,31⟩ ⟨60,0⟩ ⟨12,-3⟩ 2) (.leaf ⟨71,58⟩ ⟨128,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨56,71⟩ ⟨0,0⟩ ⟨128,-4⟩ 2)) (.splitX2 (.leafQ3 4) (.leaf ⟨42,35⟩ ⟨88,0⟩ ⟨0,0⟩ 2))))
private theorem c_48 : checkTwoVarTree true (753664) (622592) (32768) (32768) (606208) (770048) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨59,80⟩ ⟨0,0⟩ ⟨128,8⟩ 3)) (.splitX2 (.leafQ3 3) (.leaf ⟨50,37⟩ ⟨92,-8⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_49 : checkTwoVarTree true (753664) (622592) (32768) (32768) (638976) (770048) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (753664) (622592) (32768) (32768) (622592) (770048) (32768) (16384) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (720896) (622592) (65536) (32768) (622592) (770048) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitY2 t_46 t_51
private theorem c_52 : checkTwoVarTree true (720896) (589824) (65536) (65536) (622592) (770048) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_46 c_51
private def t_53 : TwoVarTree := .splitY3 t_45 t_52
private theorem c_53 : checkTwoVarTree true (720896) (589824) (65536) (65536) (622592) (753664) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_45 c_52
private def t_54 : TwoVarTree := .splitX3 t_40 t_53
private theorem c_54 : checkTwoVarTree true (720896) (589824) (65536) (65536) (589824) (753664) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_40 c_53
private def t_55 : TwoVarTree := .splitX2 t_33 t_54
private theorem c_55 : checkTwoVarTree true (655360) (589824) (131072) (65536) (589824) (753664) (65536) (32768) t_55 = true := combine_splitX2 (by decide) c_33 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨50,69⟩ ⟨20,0⟩ ⟨140,-8⟩ 2) (.leaf ⟨30,57⟩ ⟨0,0⟩ ⟨144,16⟩ 2)) (.splitY3 (.leaf ⟨8,15⟩ ⟨0,0⟩ ⟨34,3⟩ 2) (.leaf ⟨32,41⟩ ⟨0,0⟩ ⟨124,-4⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨57,71⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨30,49⟩ ⟨0,0⟩ ⟨112,8⟩ 3)) (.splitY3 (.leaf ⟨53,67⟩ ⟨16,0⟩ ⟨128,-16⟩ 3) (.leaf ⟨32,41⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_56 : checkTwoVarTree true (589824) (688128) (65536) (32768) (557056) (737280) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨31,49⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨34,51⟩ ⟨152,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨30,41⟩ ⟨7,0⟩ ⟨128,-6⟩ 2) (.leaf ⟨17,40⟩ ⟨124,28⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨4,5⟩ ⟨0,0⟩ ⟨16,0⟩ 2) (.leaf ⟨32,40⟩ ⟨15,-1⟩ ⟨126,-2⟩ 2)) (.splitY2 (.leaf ⟨32,41⟩ ⟨15,-1⟩ ⟨128,-8⟩ 3) (.leaf ⟨18,39⟩ ⟨0,0⟩ ⟨128,24⟩ 4))))
private theorem c_57 : checkTwoVarTree true (557056) (753664) (32768) (32768) (557056) (737280) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.leaf ⟨34,43⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨34,45⟩ ⟨120,2⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨17,20⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨19,25⟩ ⟨80,0⟩ ⟨0,0⟩ 1))))
private theorem c_58 : checkTwoVarTree true (622592) (753664) (32768) (32768) (557056) (737280) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (589824) (753664) (65536) (32768) (557056) (737280) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY2 t_56 t_59
private theorem c_60 : checkTwoVarTree true (589824) (720896) (65536) (65536) (557056) (737280) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨15,25⟩ ⟨0,0⟩ ⟨76,4⟩ 3) .skip) .skip)
private theorem c_61 : checkTwoVarTree true (557056) (688128) (32768) (32768) (557056) (770048) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨3,5⟩ ⟨0,0⟩ ⟨12,0⟩ 2) (.leaf ⟨15,21⟩ ⟨0,0⟩ ⟨60,-4⟩ 2)) (.splitY2 (.leaf ⟨30,45⟩ ⟨0,0⟩ ⟨128,-2⟩ 2) (.splitX2 (.leafQ3 3) (.leafQ3 5)))) (.splitY3 (.splitY2 (.leaf ⟨16,25⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨16,25⟩ ⟨0,0⟩ ⟨72,2⟩ 3)) (.splitY2 .skip (.leaf ⟨9,12⟩ ⟨0,0⟩ ⟨44,0⟩ 6))))
private theorem c_62 : checkTwoVarTree true (622592) (688128) (32768) (32768) (557056) (770048) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (589824) (688128) (65536) (32768) (557056) (770048) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨17,39⟩ ⟨0,0⟩ ⟨128,24⟩ 2) (.leaf ⟨17,39⟩ ⟨34,6⟩ ⟨104,14⟩ 4)) (.splitY2 (.leaf ⟨17,24⟩ ⟨0,0⟩ ⟨100,-2⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_64 : checkTwoVarTree true (557056) (753664) (32768) (32768) (540672) (770048) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨6,13⟩ ⟨0,0⟩ ⟨44,8⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_65 : checkTwoVarTree true (557056) (753664) (32768) (32768) (573440) (770048) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (557056) (753664) (32768) (32768) (557056) (770048) (32768) (16384) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨17,20⟩ ⟨68,0⟩ ⟨0,0⟩ 2) (.leaf ⟨19,23⟩ ⟨84,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨10,13⟩ ⟨46,2⟩ ⟨0,0⟩ 1)) (.leaf ⟨19,23⟩ ⟨96,0⟩ ⟨0,0⟩ 2)))
private theorem c_67 : checkTwoVarTree true (622592) (753664) (32768) (32768) (540672) (770048) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨10,11⟩ ⟨40,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨19,25⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 8))))
private theorem c_68 : checkTwoVarTree true (622592) (753664) (32768) (32768) (573440) (770048) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (622592) (753664) (32768) (32768) (557056) (770048) (32768) (16384) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (589824) (753664) (65536) (32768) (557056) (770048) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitY2 t_63 t_70
private theorem c_71 : checkTwoVarTree true (589824) (720896) (65536) (65536) (557056) (770048) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_63 c_70
private def t_72 : TwoVarTree := .splitY3 t_60 t_71
private theorem c_72 : checkTwoVarTree true (589824) (720896) (65536) (65536) (557056) (753664) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_60 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨33,40⟩ ⟨0,0⟩ ⟨112,-4⟩ 3) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨33,40⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨33,41⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨35,40⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 .skip (.splitX2 .skip (.leafQ3 2))))))
private theorem c_73 : checkTwoVarTree true (589824) (688128) (65536) (32768) (622592) (737280) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨33,46⟩ ⟨0,0⟩ ⟨142,0⟩ 2) (.leaf ⟨19,38⟩ ⟨6,0⟩ ⟨112,22⟩ 4)) (.splitY2 (.leaf ⟨19,39⟩ ⟨0,0⟩ ⟨124,24⟩ 2) (.leaf ⟨19,23⟩ ⟨0,0⟩ ⟨96,-4⟩ 7))) (.splitY3 (.splitY2 (.leaf ⟨10,13⟩ ⟨0,0⟩ ⟨44,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 4))))
private theorem c_74 : checkTwoVarTree true (557056) (753664) (32768) (32768) (622592) (737280) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨33,48⟩ ⟨2,0⟩ ⟨126,4⟩ 3) (.leaf ⟨19,25⟩ ⟨76,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨35,44⟩ ⟨136,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leafQ3 5) (.leaf ⟨20,27⟩ ⟨88,2⟩ ⟨0,0⟩ 1))))
private theorem c_75 : checkTwoVarTree true (622592) (753664) (32768) (32768) (606208) (737280) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨35,44⟩ ⟨128,2⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 4) (.leaf ⟨20,23⟩ ⟨76,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_76 : checkTwoVarTree true (622592) (753664) (32768) (32768) (638976) (737280) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (622592) (753664) (32768) (32768) (622592) (737280) (32768) (16384) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX2 t_74 t_77
private theorem c_78 : checkTwoVarTree true (589824) (753664) (65536) (32768) (622592) (737280) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_74 c_77
private def t_79 : TwoVarTree := .splitY2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (589824) (720896) (65536) (65536) (622592) (737280) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 3))) (.splitY2 .skip (.leafQ3 4))) .skip))
private theorem c_80 : checkTwoVarTree true (589824) (688128) (65536) (32768) (622592) (770048) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 6)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip))
private theorem c_81 : checkTwoVarTree true (557056) (753664) (32768) (32768) (622592) (770048) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_82 : checkTwoVarTree true (622592) (753664) (32768) (32768) (606208) (770048) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_83 : checkTwoVarTree true (622592) (753664) (32768) (32768) (638976) (770048) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (622592) (753664) (32768) (32768) (622592) (770048) (32768) (16384) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (589824) (753664) (65536) (32768) (622592) (770048) (32768) (16384) t_85 = true := combine_splitX2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitY2 t_80 t_85
private theorem c_86 : checkTwoVarTree true (589824) (720896) (65536) (65536) (622592) (770048) (32768) (16384) t_86 = true := combine_splitY2 (by decide) c_80 c_85
private def t_87 : TwoVarTree := .splitY3 t_79 t_86
private theorem c_87 : checkTwoVarTree true (589824) (720896) (65536) (65536) (622592) (753664) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_79 c_86
private def t_88 : TwoVarTree := .splitX3 t_72 t_87
private theorem c_88 : checkTwoVarTree true (589824) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_72 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨71,65⟩ ⟨144,-8⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨63,65⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨21,26⟩ ⟨56,4⟩ ⟨0,0⟩ 4))) (.leaf ⟨23,21⟩ ⟨43,0⟩ ⟨0,0⟩ 2))
private theorem c_89 : checkTwoVarTree true (720896) (688128) (65536) (32768) (557056) (737280) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,29⟩ ⟨64,8⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨30,55⟩ ⟨0,0⟩ ⟨124,4⟩ 3) (.leaf ⟨38,43⟩ ⟨128,2⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨16,23⟩ ⟨12,2⟩ ⟨40,0⟩ 3) (.leaf ⟨42,45⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨32,43⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leafQ3 4) (.leaf ⟨13,13⟩ ⟨42,0⟩ ⟨0,0⟩ 1)))))
private theorem c_90 : checkTwoVarTree true (688128) (688128) (32768) (32768) (557056) (770048) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.leaf ⟨41,37⟩ ⟨100,0⟩ ⟨0,0⟩ 6) (.leaf ⟨41,39⟩ ⟨112,0⟩ ⟨0,0⟩ 2))
private theorem c_91 : checkTwoVarTree true (753664) (688128) (32768) (32768) (557056) (770048) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (720896) (688128) (65536) (32768) (557056) (770048) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitY3 t_89 t_92
private theorem c_93 : checkTwoVarTree true (720896) (688128) (65536) (32768) (557056) (753664) (32768) (32768) t_93 = true := combine_splitY3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨42,49⟩ ⟨128,4⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨19,22⟩ ⟨70,2⟩ ⟨0,0⟩ 1) (.leaf ⟨21,22⟩ ⟨78,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨21,23⟩ ⟨88,0⟩ ⟨0,0⟩ 8)) (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)))
private theorem c_94 : checkTwoVarTree true (720896) (753664) (65536) (32768) (557056) (753664) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (720896) (720896) (65536) (65536) (557056) (753664) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨63,53⟩ ⟨120,-14⟩ ⟨0,0⟩ 2) (.leaf ⟨38,43⟩ ⟨96,4⟩ ⟨0,0⟩ 1)) (.splitY2 (.leaf ⟨37,57⟩ ⟨0,0⟩ ⟨120,12⟩ 3) (.leaf ⟨38,43⟩ ⟨112,4⟩ ⟨0,0⟩ 3)))
private theorem c_96 : checkTwoVarTree true (688128) (688128) (32768) (32768) (606208) (737280) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨39,56⟩ ⟨0,0⟩ ⟨112,12⟩ 3) (.splitX2 (.leaf ⟨37,47⟩ ⟨112,4⟩ ⟨0,0⟩ 2) (.leaf ⟨13,13⟩ ⟨32,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨43,57⟩ ⟨0,0⟩ ⟨128,8⟩ 2)) (.splitX2 (.leafQ3 3) (.leaf ⟨41,39⟩ ⟨112,0⟩ ⟨0,0⟩ 2))))
private theorem c_97 : checkTwoVarTree true (688128) (688128) (32768) (32768) (638976) (737280) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (688128) (688128) (32768) (32768) (622592) (737280) (32768) (16384) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitX3 (.leaf ⟨47,38⟩ ⟨88,-4⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨23,21⟩ ⟨43,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨49,37⟩ ⟨92,-10⟩ ⟨0,0⟩ 5) (.leaf ⟨41,39⟩ ⟨96,0⟩ ⟨0,0⟩ 2))))
private theorem c_99 : checkTwoVarTree true (753664) (688128) (32768) (32768) (622592) (737280) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (720896) (688128) (65536) (32768) (622592) (737280) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨38,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨42,49⟩ ⟨128,4⟩ ⟨0,0⟩ 2) (.leaf ⟨21,23⟩ ⟨68,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨37,40⟩ ⟨128,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨39,40⟩ ⟨120,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,23⟩ ⟨80,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2)))
private theorem c_101 : checkTwoVarTree true (720896) (753664) (65536) (32768) (622592) (737280) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (720896) (720896) (65536) (65536) (622592) (737280) (32768) (16384) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨33,42⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leafQ3 4) (.leaf ⟨39,47⟩ ⟨128,8⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_103 : checkTwoVarTree true (688128) (688128) (32768) (32768) (606208) (770048) (16384) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨35,42⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_104 : checkTwoVarTree true (688128) (688128) (32768) (32768) (638976) (770048) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (688128) (688128) (32768) (32768) (622592) (770048) (32768) (16384) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY3 (.leaf ⟨41,38⟩ ⟨96,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨41,39⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨47,41⟩ ⟨112,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨23,21⟩ ⟨66,0⟩ ⟨0,0⟩ 2)))
private theorem c_106 : checkTwoVarTree true (753664) (688128) (32768) (32768) (606208) (770048) (16384) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨41,37⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨51,41⟩ ⟨112,-4⟩ ⟨0,0⟩ 2)) (.leaf ⟨41,39⟩ ⟨112,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 8)) (.splitX2 (.leafQ3 3) (.leaf ⟨42,39⟩ ⟨128,0⟩ ⟨0,0⟩ 1))))
private theorem c_107 : checkTwoVarTree true (753664) (688128) (32768) (32768) (638976) (770048) (16384) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (753664) (688128) (32768) (32768) (622592) (770048) (32768) (16384) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX2 t_105 t_108
private theorem c_109 : checkTwoVarTree true (720896) (688128) (65536) (32768) (622592) (770048) (32768) (16384) t_109 = true := combine_splitX2 (by decide) c_105 c_108
private def t_110 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨21,26⟩ ⟨80,4⟩ ⟨0,0⟩ 4) (.leaf ⟨21,23⟩ ⟨84,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨11,13⟩ ⟨44,2⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,23⟩ ⟨92,0⟩ ⟨0,0⟩ 2)))
private theorem c_110 : checkTwoVarTree true (688128) (753664) (32768) (32768) (606208) (770048) (16384) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨11,12⟩ ⟨40,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leafQ3 3) (.leaf ⟨22,23⟩ ⟨96,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_111 : checkTwoVarTree true (688128) (753664) (32768) (32768) (638976) (770048) (16384) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX3 t_110 t_111
private theorem c_112 : checkTwoVarTree true (688128) (753664) (32768) (32768) (622592) (770048) (32768) (16384) t_112 = true := combine_splitX3 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitX3 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨23,22⟩ ⟨88,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))))
private theorem c_113 : checkTwoVarTree true (753664) (753664) (32768) (32768) (622592) (770048) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (720896) (753664) (65536) (32768) (622592) (770048) (32768) (16384) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY2 t_109 t_114
private theorem c_115 : checkTwoVarTree true (720896) (720896) (65536) (65536) (622592) (770048) (32768) (16384) t_115 = true := combine_splitY2 (by decide) c_109 c_114
private def t_116 : TwoVarTree := .splitY3 t_102 t_115
private theorem c_116 : checkTwoVarTree true (720896) (720896) (65536) (65536) (622592) (753664) (32768) (32768) t_116 = true := combine_splitY3 (by decide) c_102 c_115
private def t_117 : TwoVarTree := .splitX3 t_95 t_116
private theorem c_117 : checkTwoVarTree true (720896) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_95 c_116
private def t_118 : TwoVarTree := .splitX2 t_88 t_117
private theorem c_118 : checkTwoVarTree true (655360) (720896) (131072) (65536) (589824) (753664) (65536) (32768) t_118 = true := combine_splitX2 (by decide) c_88 c_117
private def t_119 : TwoVarTree := .splitY2 t_55 t_118
private theorem c_119 : checkTwoVarTree true (655360) (655360) (131072) (131072) (589824) (753664) (65536) (32768) t_119 = true := combine_splitY2 (by decide) c_55 c_118
private def t_120 : TwoVarTree := .splitY3 t_32 t_119
private theorem c_120 : checkTwoVarTree true (655360) (655360) (131072) (131072) (589824) (720896) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_32 c_119

def s3_tree_385 : TwoVarTree := t_120
theorem s3_cert_385 : checkTwoVarTree true (655360) (655360) (131072) (131072) (589824) (720896) (65536) (65536) s3_tree_385 = true := c_120

end DualSmale
