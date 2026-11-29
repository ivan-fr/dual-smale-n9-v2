import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨51,-59⟩ ⟨0,0⟩ 3) (.leaf ⟨112,6⟩ ⟨89,-92⟩ ⟨0,0⟩ 3)) (.leaf ⟨95,86⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨136,0⟩ ⟨84,-105⟩ ⟨0,0⟩ 6)) (.leaf ⟨62,79⟩ ⟨128,14⟩ ⟨0,0⟩ 4)) (.leaf ⟨112,-4⟩ ⟨94,-93⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-983040) (65536) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨103,90⟩ ⟨128,-22⟩ ⟨0,0⟩ 4) (.leaf ⟨72,103⟩ ⟨128,10⟩ ⟨0,0⟩ 3)) (.leaf ⟨120,4⟩ ⟨111,-110⟩ ⟨0,0⟩ 3)) (.leaf ⟨71,82⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨77,95⟩ ⟨128,4⟩ ⟨0,0⟩ 5) (.leaf ⟨64,-12⟩ ⟨35,-65⟩ ⟨0,0⟩ 4)) (.leaf ⟨48,75⟩ ⟨128,22⟩ ⟨0,0⟩ 3)) (.leaf ⟨112,8⟩ ⟨123,-112⟩ ⟨0,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-983040) (65536) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-983040) (65536) (65536) (65536) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨97,-83⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨36,-53⟩ ⟨0,0⟩ 3))
private theorem c_3 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-983040) (65536) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-983040) (65536) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨23,-19⟩ ⟨0,0⟩ 1)
private theorem c_5 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-851968) (65536) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-917504) (65536) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨112,6⟩ ⟨123,-106⟩ ⟨0,0⟩ 5)) (.leaf ⟨76,69⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨96,8⟩ ⟨113,-106⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨89,-92⟩ ⟨0,0⟩ 4)))
private theorem c_7 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-983040) (196608) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨79,100⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨96,-4⟩ ⟨97,-124⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨86,-95⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨54,73⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨44,53⟩ ⟨130,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨43,-47⟩ ⟨0,0⟩ 3)))
private theorem c_8 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-983040) (196608) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-983040) (196608) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨49,-41⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨77,-103⟩ ⟨0,0⟩ 2) (.leaf ⟨37,31⟩ ⟨112,16⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨73,-105⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨19,19⟩ ⟨96,2⟩ ⟨0,0⟩ 7) (.leaf ⟨11,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_10 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-983040) (196608) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-983040) (196608) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_12 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-851968) (196608) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-917504) (196608) (131072) (65536) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-917504) (131072) (131072) (131072) t_14 = true := combine_splitY3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨32,0⟩ ⟨20,-25⟩ ⟨0,0⟩ 3) (.leaf ⟨96,-4⟩ ⟨94,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨53,54⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨81,-99⟩ ⟨0,0⟩ 3) (.leaf ⟨39,58⟩ ⟨128,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨53,42⟩ ⟨120,-16⟩ ⟨0,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-983040) (65536) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨19,40⟩ ⟨64,12⟩ ⟨0,0⟩ 5) (.leaf ⟨16,28⟩ ⟨62,9⟩ ⟨0,0⟩ 2)) (.leaf ⟨25,31⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨38,69⟩ ⟨128,14⟩ ⟨0,0⟩ 5) (.leaf ⟨29,50⟩ ⟨128,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨30,37⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_16 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-983040) (65536) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-983040) (65536) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.leaf ⟨37,43⟩ ⟨152,16⟩ ⟨0,0⟩ 7) .skip)
private theorem c_18 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-983040) (65536) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-983040) (65536) (65536) (65536) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_20 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-851968) (65536) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-917504) (65536) (131072) (65536) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨45,84⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨48,4⟩ ⟨67,-74⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,-8⟩ ⟨99,-129⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨45,65⟩ ⟨128,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨48,6⟩ ⟨55,-65⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,47⟩ ⟨136,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨51,53⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_22 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-983040) (196608) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨48,8⟩ ⟨59,-66⟩ ⟨0,0⟩ 5) (.leaf ⟨32,39⟩ ⟨128,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨33,41⟩ ⟨140,8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨25,55⟩ ⟨124,16⟩ ⟨0,0⟩ 7) (.leaf ⟨29,35⟩ ⟨136,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨41,-49⟩ ⟨0,0⟩ 2)))
private theorem c_23 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-983040) (196608) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-983040) (196608) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨21,23⟩ ⟨104,0⟩ ⟨0,0⟩ 4) (.leaf ⟨21,19⟩ ⟨120,0⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_25 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-983040) (196608) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-983040) (196608) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_27 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-851968) (196608) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-917504) (196608) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY3 t_21 t_28
private theorem c_29 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-917504) (131072) (131072) (131072) t_29 = true := combine_splitY3 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitY2 t_14 t_29
private theorem c_30 : checkTwoVarTree true (851968) (589824) (65536) (65536) (-917504) (131072) (131072) (131072) t_30 = true := combine_splitY2 (by decide) c_14 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (983040) (589824) (65536) (65536) (-917504) (131072) (131072) (131072) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-917504) (131072) (131072) (131072) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-655360) (131072) (131072) (131072) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-786432) (131072) (262144) (131072) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨96,12⟩ ⟨124,-121⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨128,0⟩ ⟨87,-94⟩ ⟨0,0⟩ 3) (.leaf ⟨96,-4⟩ ⟨120,-137⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨96,8⟩ ⟨113,-110⟩ ⟨0,0⟩ 3)))) (.leaf ⟨25,22⟩ ⟨64,0⟩ ⟨0,0⟩ 6))))
private theorem c_35 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-983040) (327680) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨80,-4⟩ ⟨95,-145⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨29,37⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨80,12⟩ ⟨139,-123⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨27,40⟩ ⟨120,-4⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨58,69⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨88,-20⟩ ⟨51,-149⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨38,53⟩ ⟨136,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨27,47⟩ ⟨136,12⟩ ⟨0,0⟩ 5))))
private theorem c_36 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-983040) (327680) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-983040) (327680) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨72,-8⟩ ⟨129,-153⟩ ⟨0,0⟩ 3) (.leaf ⟨29,17⟩ ⟨152,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨20,17⟩ ⟨100,16⟩ ⟨0,0⟩ 7)) (.splitX3 (.splitX2 (.leaf ⟨34,29⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨21,17⟩ ⟨144,16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨34,29⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,4⟩ ⟨68,6⟩ ⟨0,0⟩ 2))))
private theorem c_38 : checkTwoVarTree true (884736) (540672) (32768) (16384) (-983040) (327680) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨18,35⟩ ⟨128,24⟩ ⟨0,0⟩ 2) (.leaf ⟨11,8⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨22,17⟩ ⟨160,16⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨18,19⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,8⟩ ⟨176,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨22,17⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_39 : checkTwoVarTree true (884736) (573440) (32768) (16384) (-983040) (327680) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-983040) (327680) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-983040) (327680) (65536) (65536) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨90,-91⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 3)) (.leaf ⟨49,31⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_42 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-851968) (327680) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-917504) (327680) (131072) (65536) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨80,4⟩ ⟨127,-141⟩ ⟨0,0⟩ 4) (.leaf ⟨80,0⟩ ⟨129,-158⟩ ⟨0,0⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨96,22⟩ ⟨126,-125⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨80,-22⟩ ⟨45,-165⟩ ⟨0,0⟩ 4)) .skip)) (.leaf ⟨27,32⟩ ⟨128,-4⟩ ⟨0,0⟩ 7))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨27,32⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_44 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-983040) (458752) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨19,32⟩ ⟨144,32⟩ ⟨0,0⟩ 3) (.leaf ⟨5,4⟩ ⟨96,16⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitX2 (.leaf ⟨19,17⟩ ⟨128,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨18,19⟩ ⟨142,16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨5,4⟩ ⟨43,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))))
private theorem c_45 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-983040) (458752) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-983040) (458752) (65536) (65536) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨89,-92⟩ ⟨0,0⟩ 2) (.leaf ⟨72,6⟩ ⟨142,-135⟩ ⟨0,0⟩ 3)) (.leaf ⟨53,41⟩ ⟨144,0⟩ ⟨0,0⟩ 3))
private theorem c_47 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-851968) (425984) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨80,-4⟩ ⟨105,-124⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨45,47⟩ ⟨144,-6⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨80,16⟩ ⟨121,-124⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨72,0⟩ ⟨136,-155⟩ ⟨0,0⟩ 5) (.leaf ⟨72,4⟩ ⟨140,-165⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨92,-89⟩ ⟨0,0⟩ 3))
private theorem c_48 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-851968) (491520) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (819200) (540672) (32768) (16384) (-851968) (458752) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨10,13⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨29,25⟩ ⟨136,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨35,31⟩ ⟨124,8⟩ ⟨0,0⟩ 2))
private theorem c_50 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-851968) (425984) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨39,48⟩ ⟨128,-18⟩ ⟨0,0⟩ 6) (.leaf ⟨24,0⟩ ⟨39,-47⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨25,50⟩ ⟨136,16⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨80,4⟩ ⟨111,-163⟩ ⟨0,0⟩ 8) (.leaf ⟨9,13⟩ ⟨32,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨7,8⟩ ⟨32,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨90,-91⟩ ⟨0,0⟩ 3))
private theorem c_51 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-851968) (491520) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (819200) (573440) (32768) (16384) (-851968) (458752) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (819200) (557056) (32768) (32768) (-851968) (458752) (65536) (65536) t_53 = true := combine_splitY2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨27,16⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨19,17⟩ ⟨128,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨27,16⟩ ⟨92,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨5,4⟩ ⟨44,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_54 : checkTwoVarTree true (884736) (557056) (32768) (32768) (-851968) (458752) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-851968) (458752) (65536) (65536) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_46 t_55
private theorem c_56 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-917504) (458752) (131072) (65536) t_56 = true := combine_splitX3 (by decide) c_46 c_55
private def t_57 : TwoVarTree := .splitY3 t_43 t_56
private theorem c_57 : checkTwoVarTree true (851968) (557056) (65536) (32768) (-917504) (393216) (131072) (131072) t_57 = true := combine_splitY3 (by decide) c_43 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨96,20⟩ ⟨122,-129⟩ ⟨0,0⟩ 7) (.leaf ⟨80,-18⟩ ⟨53,-153⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,29⟩ ⟨120,-18⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨96,16⟩ ⟨132,-137⟩ ⟨0,0⟩ 5) (.leaf ⟨20,35⟩ ⟨112,16⟩ ⟨0,0⟩ 2)))
private theorem c_58 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-983040) (294912) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨16,31⟩ ⟨112,28⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨33,55⟩ ⟨128,2⟩ ⟨0,0⟩ 5) (.leaf ⟨33,55⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨29,50⟩ ⟨128,8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨33,35⟩ ⟨188,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨39,50⟩ ⟨218,22⟩ ⟨1,0⟩ 3)))) (.leaf ⟨32,31⟩ ⟨144,-16⟩ ⟨0,0⟩ 3)))
private theorem c_59 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-983040) (360448) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-983040) (327680) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨80,-16⟩ ⟨56,-169⟩ ⟨0,0⟩ 3) (.leaf ⟨13,23⟩ ⟨68,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,9⟩ ⟨34,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨13,19⟩ ⟨58,2⟩ ⟨0,0⟩ 4) (.leaf ⟨17,20⟩ ⟨96,-8⟩ ⟨0,0⟩ 2)))
private theorem c_61 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-983040) (294912) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨25,41⟩ ⟨120,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨24,35⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨27,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨13,26⟩ ⟨74,8⟩ ⟨0,0⟩ 3) (.leaf ⟨24,35⟩ ⟨126,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨17,20⟩ ⟨110,-2⟩ ⟨0,0⟩ 3)))
private theorem c_62 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-983040) (360448) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-983040) (327680) (65536) (65536) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_60 t_63
private theorem c_64 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-983040) (327680) (65536) (65536) t_64 = true := combine_splitY2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨21,19⟩ ⟨150,4⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨14,9⟩ ⟨116,0⟩ ⟨0,0⟩ 4) (.leaf ⟨10,9⟩ ⟨120,12⟩ ⟨0,0⟩ 4))) .skip)
private theorem c_65 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-983040) (327680) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-983040) (327680) (65536) (65536) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨86,-95⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨84,-97⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_67 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-851968) (327680) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-917504) (327680) (131072) (65536) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨33,56⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨25,35⟩ ⟨178,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨21,50⟩ ⟨180,32⟩ ⟨1,0⟩ 5)) (.leaf ⟨27,29⟩ ⟨106,-18⟩ ⟨0,0⟩ 4))) (.leaf ⟨9,13⟩ ⟨60,5⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨27,35⟩ ⟨132,0⟩ ⟨0,0⟩ 5) .skip)) (.leaf ⟨3,3⟩ ⟨20,0⟩ ⟨0,0⟩ 4))))
private theorem c_69 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-983040) (458752) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨26,33⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨25,20⟩ ⟨112,-24⟩ ⟨0,0⟩ 3)) (.leaf ⟨17,20⟩ ⟨134,-2⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨22,31⟩ ⟨218,22⟩ ⟨1,0⟩ 4) (.leaf ⟨22,27⟩ ⟨218,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨40,-2⟩ ⟨0,0⟩ 3))))
private theorem c_70 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-983040) (458752) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-983040) (458752) (65536) (65536) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,9⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_72 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-983040) (458752) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-983040) (458752) (65536) (65536) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨32,-4⟩ ⟨41,-76⟩ ⟨0,0⟩ 4) (.leaf ⟨9,9⟩ ⟨56,-2⟩ ⟨0,0⟩ 2)) (.leaf ⟨25,18⟩ ⟨102,0⟩ ⟨0,0⟩ 2))
private theorem c_74 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-851968) (425984) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨29,37⟩ ⟨136,8⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨21,36⟩ ⟨218,52⟩ ⟨1,0⟩ 3)) (.leaf ⟨26,40⟩ ⟨218,70⟩ ⟨1,0⟩ 3))) (.leaf ⟨27,31⟩ ⟨128,-8⟩ ⟨0,0⟩ 7)) (.leaf ⟨3,3⟩ ⟨20,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨63,-112⟩ ⟨0,0⟩ 3))
private theorem c_75 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-851968) (491520) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (819200) (606208) (32768) (16384) (-851968) (458752) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨15,36⟩ ⟨142,32⟩ ⟨0,0⟩ 3) (.leaf ⟨10,9⟩ ⟨86,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨20,33⟩ ⟨218,60⟩ ⟨1,0⟩ 5) (.leaf ⟨7,10⟩ ⟨51,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨40,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨10,9⟩ ⟨128,8⟩ ⟨0,0⟩ 5)))
private theorem c_77 : checkTwoVarTree true (819200) (638976) (32768) (16384) (-851968) (458752) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (819200) (622592) (32768) (32768) (-851968) (458752) (65536) (65536) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_79 : checkTwoVarTree true (884736) (622592) (32768) (32768) (-851968) (458752) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-851968) (458752) (65536) (65536) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX3 t_73 t_80
private theorem c_81 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-917504) (458752) (131072) (65536) t_81 = true := combine_splitX3 (by decide) c_73 c_80
private def t_82 : TwoVarTree := .splitY3 t_68 t_81
private theorem c_82 : checkTwoVarTree true (851968) (622592) (65536) (32768) (-917504) (393216) (131072) (131072) t_82 = true := combine_splitY3 (by decide) c_68 c_81
private def t_83 : TwoVarTree := .splitY2 t_57 t_82
private theorem c_83 : checkTwoVarTree true (851968) (589824) (65536) (65536) (-917504) (393216) (131072) (131072) t_83 = true := combine_splitY2 (by decide) c_57 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree true (983040) (589824) (65536) (65536) (-917504) (393216) (131072) (131072) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-917504) (393216) (131072) (131072) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨25,19⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) .skip))) .skip)
private theorem c_86 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-655360) (393216) (131072) (131072) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-786432) (393216) (262144) (131072) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY3 t_34 t_87
private theorem c_88 : checkTwoVarTree true (917504) (589824) (131072) (65536) (-786432) (262144) (262144) (262144) t_88 = true := combine_splitY3 (by decide) c_34 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨96,16⟩ ⟨124,-135⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨34,37⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨80,10⟩ ⟨109,-134⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨34,37⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨28,39⟩ ⟨112,-10⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨21,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨15,41⟩ ⟨114,20⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨21,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_89 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-983040) (65536) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_90 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-851968) (65536) (65536) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-917504) (65536) (131072) (65536) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,21⟩ ⟨60,4⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨19,21⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨24,35⟩ ⟨120,-2⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨9,10⟩ ⟨50,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨15,37⟩ ⟨124,28⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨20,21⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨26,25⟩ ⟨204,6⟩ ⟨1,0⟩ 6) .skip) (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_92 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-983040) (196608) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_93 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-851968) (196608) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-917504) (196608) (131072) (65536) t_94 = true := combine_splitX3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_91 t_94
private theorem c_95 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-917504) (131072) (131072) (131072) t_95 = true := combine_splitY3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (851968) (753664) (65536) (32768) (-917504) (131072) (131072) (131072) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (851968) (720896) (65536) (65536) (-917504) (131072) (131072) (131072) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (983040) (720896) (65536) (65536) (-917504) (131072) (131072) (131072) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-917504) (131072) (131072) (131072) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .skip
private theorem c_100 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-655360) (131072) (131072) (131072) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-786432) (131072) (262144) (131072) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨17,27⟩ ⟨104,4⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨17,35⟩ ⟨128,22⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨17,35⟩ ⟨144,24⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨17,35⟩ ⟨144,26⟩ ⟨0,0⟩ 4) .skip))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨16,21⟩ ⟨112,-6⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨8,11⟩ ⟨76,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨8,11⟩ ⟨69,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨8,11⟩ ⟨68,0⟩ ⟨0,0⟩ 3) .skip)))) .skip)
private theorem c_102 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-983040) (327680) (65536) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨9,10⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_103 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-851968) (327680) (65536) (65536) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-917504) (327680) (131072) (65536) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨17,19⟩ ⟨112,-8⟩ ⟨0,0⟩ 4) .skip)) (.splitX3 .skip (.splitX2 (.leaf ⟨17,20⟩ ⟨136,-6⟩ ⟨0,0⟩ 4) .skip))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨4,5⟩ ⟨38,-3⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 .skip (.splitX2 (.leaf ⟨8,11⟩ ⟨102,0⟩ ⟨0,0⟩ 3) .skip)))) .skip)
private theorem c_105 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-983040) (458752) (65536) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨9,10⟩ ⟨86,0⟩ ⟨0,0⟩ 6) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨17,20⟩ ⟨140,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨5,5⟩ ⟨136,16⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨8,11⟩ ⟨100,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_106 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-851968) (458752) (65536) (65536) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-917504) (458752) (131072) (65536) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitY3 t_104 t_107
private theorem c_108 : checkTwoVarTree true (851968) (688128) (65536) (32768) (-917504) (393216) (131072) (131072) t_108 = true := combine_splitY3 (by decide) c_104 c_107
private def t_109 : TwoVarTree := .skip
private theorem c_109 : checkTwoVarTree true (851968) (753664) (65536) (32768) (-917504) (393216) (131072) (131072) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (851968) (720896) (65536) (65536) (-917504) (393216) (131072) (131072) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .skip
private theorem c_111 : checkTwoVarTree true (983040) (720896) (65536) (65536) (-917504) (393216) (131072) (131072) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-917504) (393216) (131072) (131072) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) .skip)) .skip) .skip)
private theorem c_113 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-655360) (393216) (131072) (131072) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-786432) (393216) (262144) (131072) t_114 = true := combine_splitX3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY3 t_101 t_114
private theorem c_115 : checkTwoVarTree true (917504) (720896) (131072) (65536) (-786432) (262144) (262144) (262144) t_115 = true := combine_splitY3 (by decide) c_101 c_114
private def t_116 : TwoVarTree := .splitY2 t_88 t_115
private theorem c_116 : checkTwoVarTree true (917504) (655360) (131072) (131072) (-786432) (262144) (262144) (262144) t_116 = true := combine_splitY2 (by decide) c_88 c_115

def s3_tree_228 : TwoVarTree := t_116
theorem s3_cert_228 : checkTwoVarTree true (917504) (655360) (131072) (131072) (-786432) (262144) (262144) (262144) s3_tree_228 = true := c_116

end DualSmale
