import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨9,-23⟩ ⟨0,0⟩ 6)))))) .skip)
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-983040) (196608) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨46,-67⟩ ⟨0,0⟩ 4) (.leaf ⟨128,12⟩ ⟨94,-101⟩ ⟨0,0⟩ 7))))))
private theorem c_1 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-983040) (196608) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨108,-6⟩ ⟨23,-65⟩ ⟨0,0⟩ 5) (.leaf ⟨124,0⟩ ⟨37,-82⟩ ⟨0,0⟩ 8)) (.splitY2 (.leaf ⟨71,117⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨37,131⟩ ⟨128,20⟩ ⟨0,0⟩ 3)))))
private theorem c_2 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-983040) (163840) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-1015808) (229376) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨40,-69⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨38,-67⟩ ⟨0,0⟩ 3)))
private theorem c_4 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-950272) (229376) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨17,-36⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨64,0⟩ ⟨16,-35⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨89,158⟩ ⟨212,20⟩ ⟨0,1⟩ 2)))) (.splitY2 (.splitY3 (.leaf ⟨54,115⟩ ⟨112,4⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨128,6⟩ ⟨61,-110⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨51,114⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨112,-8⟩ ⟨60,-113⟩ ⟨0,0⟩ 2)))))
private theorem c_5 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-950272) (229376) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-950272) (229376) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-983040) (229376) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-983040) (196608) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨60,101⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) .skip) (.leaf ⟨128,0⟩ ⟨75,-104⟩ ⟨0,0⟩ 6))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨75,-103⟩ ⟨0,0⟩ 2)) .skip))) (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨33,-50⟩ ⟨0,0⟩ 7) (.leaf ⟨132,12⟩ ⟨89,-108⟩ ⟨0,0⟩ 7)) (.leaf ⟨112,0⟩ ⟨96,-119⟩ ⟨0,0⟩ 7))))
private theorem c_9 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-983040) (196608) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨112,6⟩ ⟨65,-110⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨33,-55⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨74,-105⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨37,-52⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨96,-8⟩ ⟨61,-121⟩ ⟨0,0⟩ 7) (.leaf ⟨23,39⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))) (.splitX2 (.leaf ⟨51,98⟩ ⟨128,4⟩ ⟨0,0⟩ 4) (.leaf ⟨48,10⟩ ⟨56,-53⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-983040) (163840) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨48,-4⟩ ⟨33,-60⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨32,75⟩ ⟨128,18⟩ ⟨0,0⟩ 3)))) (.leaf ⟨23,40⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨128,0⟩ ⟨67,-109⟩ ⟨0,0⟩ 4) (.leaf ⟨96,10⟩ ⟨106,-123⟩ ⟨0,0⟩ 4)))
private theorem c_11 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-983040) (229376) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-983040) (196608) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-983040) (196608) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-983040) (196608) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY2 t_1 t_14
private theorem c_15 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-983040) (196608) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_1 c_14
private def t_16 : TwoVarTree := .splitX2 t_0 t_15
private theorem c_16 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-983040) (196608) (65536) (65536) t_16 = true := combine_splitX2 (by decide) c_0 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-1015808) (163840) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-1015808) (163840) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨112,-8⟩ ⟨29,-139⟩ ⟨0,0⟩ 5)))) (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨21,75⟩ ⟨214,32⟩ ⟨0,1⟩ 3)) (.splitY2 (.leaf ⟨48,4⟩ ⟨18,-63⟩ ⟨0,0⟩ 4) (.leaf ⟨36,68⟩ ⟨218,20⟩ ⟨0,1⟩ 2)))) (.splitY2 (.splitX2 (.leaf ⟨31,77⟩ ⟨218,36⟩ ⟨0,1⟩ 3) (.leaf ⟨96,-10⟩ ⟨20,-139⟩ ⟨0,0⟩ 3)) (.leaf ⟨15,90⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_19 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (147456) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨42,77⟩ ⟨218,10⟩ ⟨0,1⟩ 2))))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨17,72⟩ ⟨210,44⟩ ⟨0,1⟩ 3) (.splitY3 (.leaf ⟨96,-6⟩ ⟨37,-142⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨56,12⟩ ⟨44,-79⟩ ⟨0,0⟩ 3)))))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨21,76⟩ ⟨218,44⟩ ⟨0,1⟩ 2)) (.leaf ⟨19,83⟩ ⟨128,8⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨10,87⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨30,75⟩ ⟨144,-16⟩ ⟨0,0⟩ 3))))))
private theorem c_20 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (180224) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (163840) (32768) (32768) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-1015808) (163840) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitY2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-1015808) (163840) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨112,-6⟩ ⟨23,-63⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_24 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-950272) (163840) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨14,-47⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨112,-6⟩ ⟨21,-67⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨27,-74⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨26,-73⟩ ⟨0,0⟩ 3)))
private theorem c_25 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-950272) (163840) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨21,-77⟩ ⟨0,0⟩ 5) (.leaf ⟨64,0⟩ ⟨10,-37⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨18,-73⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨36,69⟩ ⟨64,-14⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨140,-16⟩ ⟨42,-119⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,20⟩ ⟨59,-109⟩ ⟨0,0⟩ 4) (.leaf ⟨73,115⟩ ⟨218,0⟩ ⟨0,1⟩ 4))))
private theorem c_26 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-950272) (163840) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-950272) (163840) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-950272) (163840) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨126,0⟩ ⟨31,-79⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨120,0⟩ ⟨31,-78⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨13,-76⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨144,16⟩ ⟨41,-102⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨80,134⟩ ⟨218,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨140,-24⟩ ⟨22,-123⟩ ⟨0,0⟩ 3)))))
private theorem c_29 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-950272) (163840) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨6,-75⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨36,121⟩ ⟨204,24⟩ ⟨0,1⟩ 3))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨120,-8⟩ ⟨8,-111⟩ ⟨0,0⟩ 2)) (.leaf ⟨21,143⟩ ⟨128,24⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨128,12⟩ ⟨44,-115⟩ ⟨0,0⟩ 2))))
private theorem c_30 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-950272) (163840) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨16,-111⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨128,22⟩ ⟨55,-127⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,-12⟩ ⟨29,-126⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 7))
private theorem c_31 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-950272) (163840) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-950272) (163840) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_29 t_32
private theorem c_33 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-950272) (163840) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨72,12⟩ ⟨27,-56⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨38,109⟩ ⟨210,28⟩ ⟨0,1⟩ 3)) (.leaf ⟨128,-10⟩ ⟨35,-112⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨28,59⟩ ⟨64,-14⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 5) (.leaf ⟨110,-24⟩ ⟨14,-125⟩ ⟨0,0⟩ 2)))) (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 7))
private theorem c_34 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-950272) (163840) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 5) (.leaf ⟨22,95⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_35 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-950272) (163840) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (163840) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-950272) (163840) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitY2 t_28 t_37
private theorem c_38 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-950272) (163840) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_28 c_37
private def t_39 : TwoVarTree := .splitX3 t_23 t_38
private theorem c_39 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (163840) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_23 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-1015808) (229376) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-1015808) (229376) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨96,2⟩ ⟨49,-142⟩ ⟨0,0⟩ 4)))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨19,71⟩ ⟨218,54⟩ ⟨0,1⟩ 2) (.leaf ⟨37,83⟩ ⟨144,-30⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,42⟩ ⟨64,18⟩ ⟨0,0⟩ 5) (.leaf ⟨5,42⟩ ⟨64,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨1,11⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨32,59⟩ ⟨120,-30⟩ ⟨0,0⟩ 7))))))
private theorem c_42 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (212992) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨21,83⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨16,24⟩ ⟨136,-16⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨11,18⟩ ⟨116,-4⟩ ⟨1,0⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨36,73⟩ ⟨144,-28⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨17,18⟩ ⟨130,-16⟩ ⟨1,0⟩ 3))) (.leaf ⟨15,59⟩ ⟨120,0⟩ ⟨0,0⟩ 5)))))))
private theorem c_43 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (245760) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (229376) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-1015808) (229376) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitY2 t_40 t_45
private theorem c_46 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-1015808) (229376) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-950272) (229376) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨122,-8⟩ ⟨30,-79⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨110,14⟩ ⟨44,-77⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨28,60⟩ ⟨56,-7⟩ ⟨0,0⟩ 3)))))
private theorem c_48 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-950272) (229376) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,-10⟩ ⟨23,-80⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨57,142⟩ ⟨218,22⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨54,119⟩ ⟨210,16⟩ ⟨0,1⟩ 5)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨132,2⟩ ⟨49,-116⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨112,-6⟩ ⟨39,-121⟩ ⟨0,0⟩ 3)) (.leaf ⟨36,115⟩ ⟨128,4⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨16,115⟩ ⟨128,28⟩ ⟨0,0⟩ 3)))))
private theorem c_49 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-950272) (229376) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-950272) (229376) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-950272) (229376) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨59,-6⟩ ⟨9,-45⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨48,126⟩ ⟨218,12⟩ ⟨0,1⟩ 3)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨48,107⟩ ⟨206,0⟩ ⟨0,1⟩ 5)))))
private theorem c_52 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-950272) (229376) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨32,108⟩ ⟨190,24⟩ ⟨0,1⟩ 4)) (.splitX3 .skip (.leaf ⟨126,-14⟩ ⟨11,-128⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨36,103⟩ ⟨190,4⟩ ⟨0,1⟩ 2)) (.leaf ⟨19,119⟩ ⟨128,-4⟩ ⟨0,0⟩ 5))))
private theorem c_53 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-950272) (229376) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,10⟩ ⟨26,-63⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨6,28⟩ ⟨32,1⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,114⟩ ⟨128,8⟩ ⟨0,0⟩ 6) (.leaf ⟨112,-16⟩ ⟨17,-143⟩ ⟨0,0⟩ 4)) (.leaf ⟨114,-24⟩ ⟨2,-143⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨22,65⟩ ⟨200,40⟩ ⟨0,1⟩ 3))) (.leaf ⟨112,-2⟩ ⟨26,-143⟩ ⟨0,0⟩ 3))))
private theorem c_54 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-950272) (229376) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-950272) (229376) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-950272) (229376) (32768) (32768) t_56 = true := combine_splitY2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨35,127⟩ ⟨128,4⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨128,12⟩ ⟨43,-124⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨45,118⟩ ⟨144,-28⟩ ⟨0,0⟩ 4)) (.leaf ⟨110,-2⟩ ⟨33,-125⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨20,115⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨15,107⟩ ⟨132,12⟩ ⟨0,0⟩ 3))))
private theorem c_57 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-950272) (229376) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,29⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨50,81⟩ ⟨218,12⟩ ⟨0,1⟩ 3)) (.leaf ⟨48,-4⟩ ⟨13,-61⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨37,78⟩ ⟨218,30⟩ ⟨0,1⟩ 2) (.leaf ⟨25,82⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,8⟩ ⟨53,-139⟩ ⟨0,0⟩ 2))))
private theorem c_58 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-950272) (229376) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-950272) (229376) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 4) (.leaf ⟨112,24⟩ ⟨80,-141⟩ ⟨0,0⟩ 6)) (.leaf ⟨112,-14⟩ ⟨19,-157⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨48,14⟩ ⟨39,-63⟩ ⟨0,0⟩ 7) (.leaf ⟨-5,42⟩ ⟨64,30⟩ ⟨0,0⟩ 4)) (.leaf ⟨20,26⟩ ⟨162,0⟩ ⟨1,0⟩ 5))))
private theorem c_60 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-950272) (229376) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.leaf ⟨11,44⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨29,64⟩ ⟨136,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨12,63⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))
private theorem c_61 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-950272) (229376) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-950272) (229376) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (229376) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := .splitX2 t_56 t_63
private theorem c_64 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-950272) (229376) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_56 c_63
private def t_65 : TwoVarTree := .splitY2 t_51 t_64
private theorem c_65 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-950272) (229376) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_51 c_64
private def t_66 : TwoVarTree := .splitX3 t_46 t_65
private theorem c_66 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (229376) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_46 c_65
private def t_67 : TwoVarTree := .splitY3 t_39 t_66
private theorem c_67 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (196608) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_39 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨63,108⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨41,93⟩ ⟨128,8⟩ ⟨0,0⟩ 4)))))) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨31,-71⟩ ⟨0,0⟩ 2) (.leaf ⟨66,123⟩ ⟨128,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨57,-115⟩ ⟨0,0⟩ 4)))
private theorem c_68 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-983040) (163840) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨50,55⟩ ⟨64,-20⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨55,123⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨53,109⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,12⟩ ⟨63,-118⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨59,119⟩ ⟨144,-12⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨59,-114⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨57,-114⟩ ⟨0,0⟩ 3))))
private theorem c_69 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-983040) (229376) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-983040) (196608) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨30,45⟩ ⟨64,-20⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨27,120⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨27,58⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨112,16⟩ ⟨89,-131⟩ ⟨0,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.leaf ⟨96,-6⟩ ⟨46,-133⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨15,42⟩ ⟨64,0⟩ ⟨0,0⟩ 7))))) (.splitX2 (.leaf ⟨128,0⟩ ⟨47,-119⟩ ⟨0,0⟩ 5) (.leaf ⟨46,73⟩ ⟨128,-16⟩ ⟨0,0⟩ 4)))
private theorem c_71 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-983040) (163840) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨48,-4⟩ ⟨25,-65⟩ ⟨0,0⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨35,80⟩ ⟨128,-6⟩ ⟨0,0⟩ 6) (.leaf ⟨36,69⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨35,67⟩ ⟨128,-8⟩ ⟨0,0⟩ 4))))))
private theorem c_72 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-1015808) (229376) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨35,118⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨49,-118⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨47,-119⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨15,41⟩ ⟨64,8⟩ ⟨0,0⟩ 5) (.leaf ⟨46,59⟩ ⟨126,-34⟩ ⟨0,0⟩ 4)))
private theorem c_73 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-950272) (229376) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-983040) (229376) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY3 t_71 t_74
private theorem c_75 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-983040) (196608) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_71 c_74
private def t_76 : TwoVarTree := .splitY2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-983040) (196608) (65536) (65536) t_76 = true := combine_splitY2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨49,83⟩ ⟨128,-10⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨65,-111⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨31,31⟩ ⟨64,-12⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨96,-2⟩ ⟨75,-127⟩ ⟨0,0⟩ 5)))) (.splitY2 (.leaf ⟨49,72⟩ ⟨144,-12⟩ ⟨0,0⟩ 7) (.leaf ⟨96,22⟩ ⟨127,-138⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨66,-109⟩ ⟨0,0⟩ 3))
private theorem c_77 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (163840) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨23,83⟩ ⟨128,24⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨96,14⟩ ⟨85,-124⟩ ⟨0,0⟩ 4)))) (.splitY3 (.splitX3 .skip (.leaf ⟨53,76⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨24,3⟩ ⟨23,-35⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitY3 (.leaf ⟨96,20⟩ ⟨113,-137⟩ ⟨0,0⟩ 5) (.leaf ⟨96,22⟩ ⟨122,-145⟩ ⟨0,0⟩ 6)) (.leaf ⟨80,12⟩ ⟨101,-137⟩ ⟨0,0⟩ 4)))
private theorem c_78 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-1015808) (229376) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX2 (.leaf ⟨57,80⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨80,2⟩ ⟨111,-138⟩ ⟨0,0⟩ 3))
private theorem c_79 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-950272) (229376) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (229376) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY3 t_77 t_80
private theorem c_81 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (196608) (65536) (65536) t_81 = true := combine_splitY3 (by decide) c_77 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨47,80⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨52,71⟩ ⟨144,-16⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨47,80⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨48,59⟩ ⟨128,-20⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨30,81⟩ ⟨152,16⟩ ⟨0,0⟩ 7) (.leaf ⟨96,20⟩ ⟨111,-144⟩ ⟨0,0⟩ 6))) (.leaf ⟨26,47⟩ ⟨120,-4⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨64,-111⟩ ⟨0,0⟩ 2))
private theorem c_82 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (163840) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨12,35⟩ ⟨64,10⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨96,6⟩ ⟨76,-143⟩ ⟨0,0⟩ 3) (.leaf ⟨80,18⟩ ⟨97,-125⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨80,0⟩ ⟨63,-143⟩ ⟨0,0⟩ 7) (.leaf ⟨29,66⟩ ⟨148,-2⟩ ⟨0,0⟩ 8))) (.leaf ⟨23,36⟩ ⟨106,-14⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨15,61⟩ ⟨128,36⟩ ⟨0,0⟩ 4) (.leaf ⟨14,43⟩ ⟨128,32⟩ ⟨0,0⟩ 2)))
private theorem c_83 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (229376) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (196608) (65536) (65536) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-983040) (196608) (65536) (65536) t_85 = true := combine_splitY2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitX2 t_76 t_85
private theorem c_86 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-983040) (196608) (65536) (65536) t_86 = true := combine_splitX2 (by decide) c_76 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨59,86⟩ ⟨218,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨43,83⟩ ⟨218,24⟩ ⟨0,1⟩ 5))) (.splitY3 (.splitX3 .skip (.leaf ⟨39,82⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨35,79⟩ ⟨128,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨14,67⟩ ⟨112,20⟩ ⟨0,0⟩ 3)))))
private theorem c_87 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-1015808) (163840) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨15,29⟩ ⟨56,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,4⟩ ⟨75,-149⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨80,-18⟩ ⟨19,-148⟩ ⟨0,0⟩ 3)) (.leaf ⟨41,60⟩ ⟨128,-24⟩ ⟨0,0⟩ 6)))
private theorem c_88 : checkTwoVarTree true (704512) (729088) (16384) (8192) (-1015808) (163840) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨96,4⟩ ⟨79,-150⟩ ⟨0,0⟩ 4) (.leaf ⟨80,-4⟩ ⟨57,-148⟩ ⟨0,0⟩ 3)) (.leaf ⟨34,59⟩ ⟨132,-8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨31,62⟩ ⟨128,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨18,51⟩ ⟨112,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,-6⟩ ⟨63,-149⟩ ⟨0,0⟩ 3)))
private theorem c_89 : checkTwoVarTree true (704512) (745472) (16384) (8192) (-1015808) (163840) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-1015808) (163840) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX2 t_87 t_90
private theorem c_91 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-1015808) (163840) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitX2 (.leaf ⟨11,87⟩ ⟨128,36⟩ ⟨0,0⟩ 7) (.leaf ⟨48,10⟩ ⟨63,-75⟩ ⟨0,0⟩ 3))
private theorem c_92 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-950272) (163840) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (163840) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨23,83⟩ ⟨128,8⟩ ⟨0,0⟩ 7) (.leaf ⟨96,8⟩ ⟨73,-135⟩ ⟨0,0⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨28,76⟩ ⟨218,38⟩ ⟨0,1⟩ 2) (.leaf ⟨19,80⟩ ⟨128,18⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,0⟩ ⟨68,-151⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨33,79⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.leaf ⟨27,24⟩ ⟨128,-48⟩ ⟨1,0⟩ 5) (.leaf ⟨7,35⟩ ⟨64,10⟩ ⟨0,0⟩ 4))))))
private theorem c_94 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-1015808) (229376) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨15,73⟩ ⟨128,22⟩ ⟨0,0⟩ 4) (.leaf ⟨80,-2⟩ ⟨56,-147⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨29,69⟩ ⟨128,-12⟩ ⟨0,0⟩ 5) (.leaf ⟨28,67⟩ ⟨134,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨21,60⟩ ⟨128,2⟩ ⟨0,0⟩ 3))))
private theorem c_95 : checkTwoVarTree true (704512) (729088) (16384) (8192) (-1015808) (229376) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨23,18⟩ ⟨138,-36⟩ ⟨1,0⟩ 4)) (.leaf ⟨80,4⟩ ⟨73,-149⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨21,15⟩ ⟨144,-32⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨31,63⟩ ⟨144,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨21,21⟩ ⟨146,-16⟩ ⟨1,0⟩ 4))))
private theorem c_96 : checkTwoVarTree true (704512) (745472) (16384) (8192) (-1015808) (229376) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-1015808) (229376) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX2 t_94 t_97
private theorem c_98 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-1015808) (229376) (32768) (32768) t_98 = true := combine_splitX2 (by decide) c_94 c_97
private def t_99 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨44,81⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨24,1⟩ ⟨18,-38⟩ ⟨0,0⟩ 5)) (.leaf ⟨24,59⟩ ⟨136,16⟩ ⟨0,0⟩ 6))
private theorem c_99 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-950272) (229376) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (229376) (65536) (32768) t_100 = true := combine_splitX3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY3 t_93 t_100
private theorem c_101 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (196608) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_93 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨9,36⟩ ⟨64,10⟩ ⟨0,0⟩ 4)) (.leaf ⟨48,2⟩ ⟨30,-77⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨8,18⟩ ⟨36,-1⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨27,71⟩ ⟨128,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨20,-4⟩ ⟨7,-38⟩ ⟨0,0⟩ 2))))
private theorem c_102 : checkTwoVarTree true (671744) (761856) (16384) (8192) (-1015808) (163840) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,29⟩ ⟨56,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨19,61⟩ ⟨128,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,4⟩ ⟨55,-154⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨8,59⟩ ⟨112,16⟩ ⟨0,0⟩ 4) (.leaf ⟨9,61⟩ ⟨128,26⟩ ⟨0,0⟩ 3)) (.leaf ⟨28,63⟩ ⟨144,-20⟩ ⟨0,0⟩ 4)))
private theorem c_103 : checkTwoVarTree true (671744) (778240) (16384) (8192) (-1015808) (163840) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (671744) (770048) (16384) (16384) (-1015808) (163840) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY2 (.leaf ⟨31,60⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨17,54⟩ ⟨142,16⟩ ⟨0,0⟩ 4))
private theorem c_105 : checkTwoVarTree true (704512) (770048) (16384) (16384) (-1015808) (163840) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-1015808) (163840) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX2 (.leaf ⟨14,33⟩ ⟨76,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨20,41⟩ ⟨128,-6⟩ ⟨0,0⟩ 2))
private theorem c_107 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-950272) (163840) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (163840) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨26,69⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨80,-8⟩ ⟨37,-152⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨35,61⟩ ⟨218,0⟩ ⟨0,1⟩ 2) (.leaf ⟨24,59⟩ ⟨130,0⟩ ⟨0,0⟩ 4))))
private theorem c_109 : checkTwoVarTree true (671744) (761856) (16384) (8192) (-1015808) (229376) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨12,37⟩ ⟨156,-8⟩ ⟨1,0⟩ 5)) (.leaf ⟨10,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨8,6⟩ ⟨148,-32⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨13,60⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.leaf ⟨13,18⟩ ⟨128,-4⟩ ⟨1,0⟩ 4))))
private theorem c_110 : checkTwoVarTree true (671744) (778240) (16384) (8192) (-1015808) (229376) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (671744) (770048) (16384) (16384) (-1015808) (229376) (32768) (32768) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,18⟩ ⟨46,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨9,22⟩ ⟨58,-2⟩ ⟨0,0⟩ 5)) (.leaf ⟨17,39⟩ ⟨120,-4⟩ ⟨0,0⟩ 3))
private theorem c_112 : checkTwoVarTree true (704512) (770048) (16384) (16384) (-1015808) (229376) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-1015808) (229376) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX2 (.leaf ⟨23,64⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨20,41⟩ ⟨136,0⟩ ⟨0,0⟩ 3))
private theorem c_114 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-950272) (229376) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (229376) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY3 t_108 t_115
private theorem c_116 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (196608) (65536) (65536) t_116 = true := combine_splitY3 (by decide) c_108 c_115
private def t_117 : TwoVarTree := .splitY2 t_101 t_116
private theorem c_117 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-983040) (196608) (65536) (65536) t_117 = true := combine_splitY2 (by decide) c_101 c_116
private def t_118 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨80,12⟩ ⟨93,-144⟩ ⟨0,0⟩ 4) (.leaf ⟨12,22⟩ ⟨63,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,39⟩ ⟨128,28⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,19⟩ ⟨64,12⟩ ⟨0,0⟩ 4))
private theorem c_118 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-983040) (163840) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,19⟩ ⟨50,0⟩ ⟨0,0⟩ 5) (.leaf ⟨12,18⟩ ⟨59,-10⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,23⟩ ⟨96,6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨13,19⟩ ⟨66,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨17,22⟩ ⟨116,0⟩ ⟨0,0⟩ 2)))
private theorem c_119 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-983040) (229376) (65536) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-983040) (196608) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,39⟩ ⟨116,28⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨15,24⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨13,38⟩ ⟨136,8⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨15,24⟩ ⟨140,-4⟩ ⟨0,0⟩ 3)))
private theorem c_121 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-983040) (196608) (65536) (65536) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-983040) (196608) (65536) (65536) t_122 = true := combine_splitY2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitX2 t_117 t_122
private theorem c_123 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-983040) (196608) (65536) (65536) t_123 = true := combine_splitX2 (by decide) c_117 c_122
private def t_124 : TwoVarTree := .splitY2 t_86 t_123
private theorem c_124 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-983040) (196608) (65536) (65536) t_124 = true := combine_splitY2 (by decide) c_86 c_123
private def t_125 : TwoVarTree := .splitX2 t_67 t_124
private theorem c_125 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-983040) (196608) (65536) (65536) t_125 = true := combine_splitX2 (by decide) c_67 c_124
private def t_126 : TwoVarTree := .splitY2 t_16 t_125
private theorem c_126 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-983040) (196608) (65536) (65536) t_126 = true := combine_splitY2 (by decide) c_16 c_125
private def t_127 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_127 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-851968) (196608) (65536) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨17,-62⟩ ⟨0,0⟩ 3))))
private theorem c_128 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-851968) (196608) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨33,-55⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨128,0⟩ ⟨48,-119⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))))))
private theorem c_129 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-851968) (196608) (65536) (65536) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitX2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-851968) (196608) (65536) (65536) t_130 = true := combine_splitX2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := .splitY2 t_127 t_130
private theorem c_131 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-851968) (196608) (65536) (65536) t_131 = true := combine_splitY2 (by decide) c_127 c_130
private def t_132 : TwoVarTree := .splitX3 t_126 t_131
private theorem c_132 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-917504) (196608) (131072) (65536) t_132 = true := combine_splitX3 (by decide) c_126 c_131

def s3_tree_221 : TwoVarTree := t_132
theorem s3_cert_221 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-917504) (196608) (131072) (65536) s3_tree_221 = true := c_132

end DualSmale
