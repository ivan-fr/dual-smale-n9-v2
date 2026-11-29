import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_0 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_1 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (720896) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (688128) (622592) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,-68⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_3 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (753664) (606208) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨132,8⟩ ⟨0,0⟩ ⟨64,-105⟩ 3) (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨78,-107⟩ 3)) (.splitX3 (.leaf ⟨124,8⟩ ⟨0,0⟩ ⟨61,-96⟩ 3) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨75,-106⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨23,57⟩ ⟨0,0⟩ ⟨64,8⟩ 3) (.leaf ⟨57,79⟩ ⟨0,0⟩ ⟨128,-8⟩ 4)) (.splitX3 (.leaf ⟨52,113⟩ ⟨0,0⟩ ⟨128,12⟩ 3) (.leaf ⟨59,79⟩ ⟨0,0⟩ ⟨128,-6⟩ 4))))
private theorem c_4 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (753664) (638976) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (753664) (622592) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (720896) (622592) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)
private theorem c_7 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (720896) (622592) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (720896) (622592) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (720896) (589824) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_10 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (720896) (557056) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_11 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (622592) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨87,104⟩ ⟨0,0⟩ ⟨128,-8⟩ 2) (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨92,-105⟩ 3)) (.splitX3 (.leaf ⟨96,99⟩ ⟨0,0⟩ ⟨128,-18⟩ 2) (.leaf ⟨79,70⟩ ⟨0,0⟩ ⟨128,-26⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨130,12⟩ ⟨0,0⟩ ⟨87,-108⟩ 2) (.leaf ⟨48,2⟩ ⟨0,0⟩ ⟨43,-52⟩ 3)) (.splitX3 (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨84,-107⟩ 2) (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨103,-119⟩ 3))))
private theorem c_12 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (753664) (606208) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨45,99⟩ ⟨0,0⟩ ⟨128,12⟩ 3) (.leaf ⟨35,81⟩ ⟨0,0⟩ ⟨128,22⟩ 4)) (.splitX3 (.leaf ⟨49,98⟩ ⟨0,0⟩ ⟨128,8⟩ 3) (.leaf ⟨37,81⟩ ⟨0,0⟩ ⟨128,20⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨50,81⟩ ⟨0,0⟩ ⟨128,-8⟩ 4) (.leaf ⟨96,12⟩ ⟨0,0⟩ ⟨105,-121⟩ 5)) (.splitX3 (.leaf ⟨52,81⟩ ⟨0,0⟩ ⟨128,-8⟩ 4) (.leaf ⟨48,-4⟩ ⟨0,0⟩ ⟨39,-68⟩ 5))))
private theorem c_13 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (753664) (638976) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (753664) (622592) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (720896) (622592) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨138,-6⟩ ⟨0,0⟩ ⟨71,-107⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨65,102⟩ ⟨0,0⟩ ⟨128,4⟩ 2) .skip) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨55,81⟩ ⟨0,0⟩ ⟨128,-8⟩ 4) .skip) .skip))))
private theorem c_16 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (720896) (622592) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (720896) (622592) (65536) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY3 t_10 t_17
private theorem c_18 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (720896) (589824) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_10 c_17
private def t_19 : TwoVarTree := .splitY2 t_9 t_18
private theorem c_19 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (720896) (589824) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_9 c_18
private def t_20 : TwoVarTree := .splitX3 t_0 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (655360) (589824) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_0 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨7,-12⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-48⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_21 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (589824) (688128) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_22 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (688128) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-47⟩ 3)
private theorem c_23 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (671744) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8)
private theorem c_24 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (622592) (704512) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨62,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨62,-2⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨45,-77⟩ 2) (.leaf ⟨128,-6⟩ ⟨0,0⟩ ⟨43,-122⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨63,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨41,-77⟩ 3) (.leaf ⟨64,8⟩ ⟨0,0⟩ ⟨32,-61⟩ 3))))
private theorem c_25 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (622592) (704512) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.leaf ⟨106,0⟩ ⟨0,0⟩ ⟨41,-77⟩ 3) (.leaf ⟨128,4⟩ ⟨0,0⟩ ⟨57,-121⟩ 5))
private theorem c_26 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (622592) (704512) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (622592) (704512) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (704512) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitY3 t_23 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (688128) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitX3 t_22 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (589824) (688128) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_22 c_29
private def t_31 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-47⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨59,123⟩ ⟨0,0⟩ ⟨112,2⟩ 3) (.leaf ⟨128,4⟩ ⟨0,0⟩ ⟨55,-121⟩ 4)) .skip))))
private theorem c_31 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (589824) (688128) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (589824) (688128) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_21 t_32
private theorem c_33 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (589824) (688128) (65536) (32768) t_33 = true := combine_splitY2 (by decide) c_21 c_32
private def t_34 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_34 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (557056) (737280) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨124,2⟩ ⟨0,0⟩ ⟨28,-79⟩ 2) (.leaf ⟨48,2⟩ ⟨0,0⟩ ⟨15,-36⟩ 3)) (.splitX3 (.leaf ⟨120,4⟩ ⟨0,0⟩ ⟨28,-79⟩ 2) (.leaf ⟨144,8⟩ ⟨0,0⟩ ⟨47,-111⟩ 3))))
private theorem c_35 : checkTwoVarTree true (-1015808) (16384) (32768) (16384) (557056) (770048) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-2,-1⟩ ⟨136,-82⟩ ⟨0,1⟩ 3) (.leaf ⟨-1,0⟩ ⟨48,-36⟩ ⟨0,1⟩ 4)) (.splitX3 (.leaf ⟨58,0⟩ ⟨0,0⟩ ⟨14,-39⟩ 3) (.leaf ⟨51,138⟩ ⟨0,0⟩ ⟨128,-4⟩ 4)))
private theorem c_36 : checkTwoVarTree true (-1015808) (49152) (32768) (16384) (557056) (770048) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (557056) (770048) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 (.leaf ⟨122,0⟩ ⟨0,0⟩ ⟨29,-79⟩ 3) (.leaf ⟨43,126⟩ ⟨0,0⟩ ⟨112,0⟩ 6))
private theorem c_38 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (557056) (770048) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (557056) (770048) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨48,-28⟩ ⟨0,1⟩ 4) (.leaf ⟨0,-1⟩ ⟨71,28⟩ ⟨0,0⟩ 7)) (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨14,-39⟩ 3) (.leaf ⟨57,128⟩ ⟨0,0⟩ ⟨128,-16⟩ 4)))
private theorem c_40 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (557056) (770048) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-2,1⟩ ⟨128,-88⟩ ⟨0,1⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨72,0⟩ ⟨0,0⟩ 2) (.leaf ⟨33,122⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 (.leaf ⟨52,0⟩ ⟨0,0⟩ ⟨14,-39⟩ 3) (.leaf ⟨130,-20⟩ ⟨0,0⟩ ⟨14,-127⟩ 4)))
private theorem c_41 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (557056) (770048) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (557056) (770048) (32768) (16384) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 (.leaf ⟨108,2⟩ ⟨0,0⟩ ⟨29,-78⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨4,-29⟩ 6))
private theorem c_43 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (557056) (770048) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (557056) (770048) (32768) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (557056) (770048) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitY3 t_34 t_45
private theorem c_46 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (557056) (753664) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_34 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-2,1⟩ ⟨112,-36⟩ ⟨1,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨108,6⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨-2,1⟩ ⟨112,-40⟩ ⟨1,0⟩ 3) (.leaf ⟨64,12⟩ ⟨0,0⟩ ⟨31,-54⟩ 4))) (.splitX3 (.leaf ⟨110,2⟩ ⟨0,0⟩ ⟨36,-73⟩ 2) (.leaf ⟨128,20⟩ ⟨0,0⟩ ⟨55,-108⟩ 4)))
private theorem c_47 : checkTwoVarTree true (-1015808) (16384) (32768) (16384) (622592) (737280) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-2,1⟩ ⟨112,-72⟩ ⟨1,0⟩ 3) (.leaf ⟨32,-3⟩ ⟨0,0⟩ ⟨5,-31⟩ 4)) (.splitX3 (.leaf ⟨-2,-1⟩ ⟨138,-82⟩ ⟨0,1⟩ 2) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,-31⟩ 4))) (.splitX3 (.leaf ⟨26,1⟩ ⟨0,0⟩ ⟨9,-18⟩ 3) (.leaf ⟨128,-10⟩ ⟨0,0⟩ ⟨25,-124⟩ 4)))
private theorem c_48 : checkTwoVarTree true (-1015808) (49152) (32768) (16384) (622592) (737280) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (622592) (737280) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.leaf ⟨108,6⟩ ⟨0,0⟩ ⟨37,-73⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,-54⟩ 4))
private theorem c_50 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (622592) (737280) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (622592) (737280) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨138,-18⟩ ⟨0,0⟩ ⟨26,-119⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 6)) (.splitX3 (.leaf ⟨55,140⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,-123⟩ 7)))
private theorem c_52 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (622592) (737280) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (622592) (737280) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,-63⟩ 6) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,-63⟩ 5)) (.splitY3 (.leaf ⟨23,132⟩ ⟨0,0⟩ ⟨128,16⟩ 2) (.leaf ⟨64,-8⟩ ⟨0,0⟩ ⟨10,-71⟩ 3))) (.splitY3 (.leaf ⟨132,-14⟩ ⟨0,0⟩ ⟨23,-134⟩ 3) (.leaf ⟨56,2⟩ ⟨0,0⟩ ⟨18,-63⟩ 3))) (.splitY3 (.leaf ⟨3,109⟩ ⟨0,0⟩ ⟨128,26⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-125⟩ 3)))
private theorem c_54 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (622592) (770048) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨15,128⟩ ⟨0,0⟩ ⟨124,20⟩ 3) (.leaf ⟨35,109⟩ ⟨0,0⟩ ⟨128,-8⟩ 4)) (.splitY3 (.leaf ⟨9,54⟩ ⟨0,0⟩ ⟨64,5⟩ 4) .skip))
private theorem c_55 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (622592) (770048) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (622592) (770048) (32768) (16384) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨35,80⟩ ⟨0,0⟩ ⟨96,-14⟩ 3) (.leaf ⟨34,83⟩ ⟨0,1⟩ ⟨218,22⟩ 4)) (.splitY3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨17,-62⟩ 4) (.leaf ⟨15,91⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨136,12⟩ ⟨0,0⟩ ⟨49,-141⟩ 3) (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨71,-126⟩ 5)) (.splitY3 (.leaf ⟨28,3⟩ ⟨0,0⟩ ⟨12,-35⟩ 5) (.splitY2 .skip (.leaf ⟨17,91⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))))
private theorem c_57 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (622592) (770048) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (622592) (770048) (32768) (16384) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY3 t_53 t_58
private theorem c_59 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (622592) (753664) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .splitX3 t_46 t_59
private theorem c_60 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (589824) (753664) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_46 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-49⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨20,-5⟩ ⟨0,0⟩ ⟨1,-14⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨47,141⟩ ⟨0,0⟩ ⟨112,2⟩ 3) .skip) .skip))) .skip)
private theorem c_61 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (589824) (753664) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (589824) (753664) (65536) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_63 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (737280) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-2,1⟩ ⟨128,-86⟩ ⟨0,1⟩ 2) (.leaf ⟨-1,0⟩ ⟨58,-48⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,-2⟩ ⟨104,-8⟩ ⟨-2,2⟩ 4)) (.splitX3 (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨28,-93⟩ 3) (.leaf ⟨24,123⟩ ⟨0,0⟩ ⟨128,6⟩ 5)))
private theorem c_64 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (557056) (770048) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,-2⟩ ⟨92,64⟩ ⟨-2,1⟩ 5) (.leaf ⟨-1,-2⟩ ⟨92,54⟩ ⟨-2,1⟩ 5)) (.splitX3 (.leaf ⟨41,138⟩ ⟨0,0⟩ ⟨128,6⟩ 3) (.leaf ⟨132,-16⟩ ⟨0,0⟩ ⟨16,-143⟩ 7)))
private theorem c_65 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (557056) (770048) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (557056) (770048) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX3 (.leaf ⟨36,145⟩ ⟨0,0⟩ ⟨128,10⟩ 4) (.splitY3 (.leaf ⟨51,120⟩ ⟨0,0⟩ ⟨128,-8⟩ 2) (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨9,-127⟩ 3)))
private theorem c_67 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (557056) (770048) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (557056) (770048) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,2⟩ ⟨0,0⟩ ⟨43,-116⟩ 7) (.leaf ⟨33,124⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨11,31⟩ ⟨0,0⟩ ⟨32,-2⟩ 8) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,-127⟩ 5)))
private theorem c_69 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (557056) (770048) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (770048) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_63 t_70
private theorem c_71 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (557056) (753664) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_63 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨138,-12⟩ ⟨0,0⟩ ⟨30,-133⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,-123⟩ 4)) (.splitX3 (.leaf ⟨49,123⟩ ⟨0,0⟩ ⟨128,-8⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,-123⟩ 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,-62⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-123⟩ 3))))
private theorem c_72 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (737280) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-63⟩ 5) (.splitY3 (.leaf ⟨11,44⟩ ⟨0,0⟩ ⟨68,0⟩ 7) (.splitY2 (.leaf ⟨15,92⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨36,73⟩ ⟨0,0⟩ ⟨144,-6⟩ 3) (.leaf ⟨96,18⟩ ⟨0,0⟩ ⟨87,-164⟩ 3)) (.splitX3 (.leaf ⟨96,-2⟩ ⟨0,0⟩ ⟨52,-157⟩ 3) (.leaf ⟨24,4⟩ ⟨0,0⟩ ⟨20,-41⟩ 3))))))
private theorem c_73 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (622592) (770048) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-126⟩ 5) (.splitY3 (.leaf ⟨104,14⟩ ⟨0,0⟩ ⟨65,-140⟩ 6) (.leaf ⟨17,92⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_74 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (622592) (770048) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (622592) (770048) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY3 (.leaf ⟨48,2⟩ ⟨0,0⟩ ⟨22,-63⟩ 4) (.leaf ⟨-5,86⟩ ⟨0,0⟩ ⟨128,40⟩ 7))
private theorem c_76 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (606208) (770048) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.leaf ⟨21,90⟩ ⟨0,0⟩ ⟨128,0⟩ 3)
private theorem c_77 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (638976) (761856) (16384) (8192) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨28,57⟩ ⟨0,0⟩ ⟨112,-20⟩ 3) (.leaf ⟨20,15⟩ ⟨1,0⟩ ⟨144,-38⟩ 3)) (.splitX3 (.leaf ⟨28,57⟩ ⟨0,0⟩ ⟨112,-18⟩ 3) (.leaf ⟨13,27⟩ ⟨1,0⟩ ⟨136,-4⟩ 6))) (.splitX2 (.splitX3 (.leaf ⟨14,29⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨17,15⟩ ⟨1,0⟩ ⟨146,-30⟩ 3)) (.splitX3 (.leaf ⟨12,17⟩ ⟨1,0⟩ ⟨128,-4⟩ 4) (.leaf ⟨18,18⟩ ⟨1,0⟩ ⟨152,-16⟩ 3))))
private theorem c_78 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (638976) (778240) (16384) (8192) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (638976) (770048) (16384) (16384) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX3 t_76 t_79
private theorem c_80 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (622592) (770048) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_76 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨104,-8⟩ ⟨0,0⟩ ⟨35,-141⟩ 4) (.leaf ⟨35,86⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨11,45⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨29,58⟩ ⟨0,0⟩ ⟨112,-22⟩ 3) (.leaf ⟨14,26⟩ ⟨1,0⟩ ⟨136,-4⟩ 5)) .skip) (.splitX2 (.splitX3 (.leaf ⟨21,25⟩ ⟨1,0⟩ ⟨164,-20⟩ 3) (.leaf ⟨15,19⟩ ⟨1,0⟩ ⟨138,0⟩ 4)) .skip))))
private theorem c_81 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (622592) (770048) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (622592) (770048) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_75 t_82
private theorem c_83 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (770048) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_75 c_82
private def t_84 : TwoVarTree := .splitY3 t_72 t_83
private theorem c_84 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (622592) (753664) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_72 c_83
private def t_85 : TwoVarTree := .splitX3 t_71 t_84
private theorem c_85 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (589824) (753664) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_71 c_84
private def t_86 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨116,-4⟩ ⟨0,0⟩ ⟨30,-93⟩ 4) (.splitY3 (.leaf ⟨52,121⟩ ⟨0,0⟩ ⟨128,-10⟩ 3) .skip)) .skip) (.splitX2 (.splitX3 (.leaf ⟨55,124⟩ ⟨0,0⟩ ⟨128,-14⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 5)) .skip))) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨44,127⟩ ⟨0,0⟩ ⟨128,-2⟩ 5) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,-31⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,-122⟩ 4)) .skip)) .skip))
private theorem c_86 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (589824) (753664) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (589824) (753664) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY2 t_62 t_87
private theorem c_88 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (589824) (753664) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_62 c_87
private def t_89 : TwoVarTree := .splitY3 t_33 t_88
private theorem c_89 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (589824) (720896) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_33 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-72⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-72⟩ 5)) (.splitX3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨49,-71⟩ 2) (.leaf ⟨128,-10⟩ ⟨0,0⟩ ⟨48,-107⟩ 3)))
private theorem c_90 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (688128) (671744) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-2,-1⟩ ⟨124,-44⟩ ⟨0,1⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨32,-77⟩ 2) (.leaf ⟨0,-1⟩ ⟨62,26⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨108,-18⟩ ⟨0,0⟩ ⟨32,-77⟩ 2) (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨55,-116⟩ 3)))
private theorem c_91 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (688128) (671744) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨67,3⟩ ⟨0,0⟩ 2) (.leaf ⟨-2,-1⟩ ⟨112,0⟩ ⟨0,1⟩ 6)) (.splitX3 (.leaf ⟨-2,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,6⟩ ⟨0,0⟩ ⟨37,-58⟩ 3))) (.splitX3 (.leaf ⟨102,-14⟩ ⟨0,0⟩ ⟨32,-77⟩ 2) (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨69,-116⟩ 3)))
private theorem c_92 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (688128) (671744) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (688128) (671744) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX3 (.leaf ⟨76,121⟩ ⟨0,0⟩ ⟨112,-2⟩ 2) (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨64,-115⟩ 4))
private theorem c_94 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (688128) (671744) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (688128) (671744) (32768) (16384) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitY2 t_90 t_95
private theorem c_96 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (688128) (671744) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_90 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨124,4⟩ ⟨0,0⟩ ⟨45,-108⟩ 4) (.leaf ⟨49,118⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨45,131⟩ ⟨0,0⟩ ⟨128,4⟩ 4) (.leaf ⟨51,117⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨5,62⟩ ⟨0,0⟩ ⟨64,16⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,-117⟩ 3)) (.splitX3 (.leaf ⟨122,2⟩ ⟨0,0⟩ ⟨46,-119⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨53,-116⟩ 3))))
private theorem c_97 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (688128) (704512) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (688128) (688128) (32768) (32768) t_98 = true := combine_splitY3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨61,106⟩ ⟨0,0⟩ ⟨144,-8⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨69,-108⟩ 3)) (.splitX3 (.leaf ⟨64,10⟩ ⟨0,0⟩ ⟨47,-60⟩ 8) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨61,-112⟩ 3) (.splitY3 (.leaf ⟨96,4⟩ ⟨0,0⟩ ⟨86,-123⟩ 3) (.leaf ⟨96,2⟩ ⟨0,0⟩ ⟨94,-139⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨63,-111⟩ 3) .skip)))
private theorem c_99 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (753664) (671744) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨83,-130⟩ 3) (.leaf ⟨20,85⟩ ⟨0,0⟩ ⟨128,30⟩ 4)) (.leaf ⟨96,-8⟩ ⟨0,0⟩ ⟨75,-157⟩ 5)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨68,-129⟩ 3) (.leaf ⟨96,-8⟩ ⟨0,0⟩ ⟨68,-145⟩ 4)) (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨77,-140⟩ 5)) .skip))
private theorem c_100 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (753664) (704512) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (753664) (688128) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX3 t_98 t_101
private theorem c_102 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (720896) (688128) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_98 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨108,-14⟩ ⟨0,0⟩ ⟨34,-77⟩ 2) .skip) .skip)) .skip) .skip)
private theorem c_103 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (720896) (688128) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (720896) (688128) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨54,-9⟩ ⟨0,0⟩ ⟨16,-46⟩ 3) (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨55,-116⟩ 4)) (.splitX3 (.leaf ⟨17,32⟩ ⟨0,0⟩ ⟨32,0⟩ 3) (.leaf ⟨34,109⟩ ⟨0,0⟩ ⟨128,24⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨64,-4⟩ ⟨0,0⟩ ⟨25,-59⟩ 3) (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨88,-115⟩ 6)) (.splitX3 (.leaf ⟨51,117⟩ ⟨0,0⟩ ⟨128,4⟩ 3) (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨89,-114⟩ 6))))
private theorem c_105 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (671744) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,-120⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨52,-117⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨47,-119⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨27,-58⟩ 3)))
private theorem c_106 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (688128) (704512) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,-120⟩ 3) (.splitY3 (.leaf ⟨15,85⟩ ⟨0,0⟩ ⟨128,36⟩ 3) (.leaf ⟨96,16⟩ ⟨0,0⟩ ⟨85,-149⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨47,-119⟩ 3) (.splitY3 (.leaf ⟨17,85⟩ ⟨0,0⟩ ⟨128,32⟩ 3) (.leaf ⟨15,29⟩ ⟨0,0⟩ ⟨56,-4⟩ 4))))
private theorem c_107 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (688128) (704512) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (704512) (32768) (16384) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitY3 t_105 t_108
private theorem c_109 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (688128) (32768) (32768) t_109 = true := combine_splitY3 (by decide) c_105 c_108
private def t_110 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨31,-56⟩ 3) (.splitY3 (.leaf ⟨47,59⟩ ⟨0,0⟩ ⟨132,-16⟩ 3) (.leaf ⟨96,20⟩ ⟨0,0⟩ ⟨127,-139⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨64,-111⟩ 3) (.splitY3 (.leaf ⟨23,29⟩ ⟨0,0⟩ ⟨64,-8⟩ 3) .skip)))
private theorem c_110 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (753664) (671744) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨56,79⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨29,64⟩ ⟨0,0⟩ ⟨138,20⟩ 3) (.leaf ⟨40,2⟩ ⟨0,0⟩ ⟨42,-73⟩ 4))) (.splitX3 (.leaf ⟨57,79⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨32,59⟩ ⟨0,0⟩ ⟨132,8⟩ 3) (.leaf ⟨26,49⟩ ⟨0,0⟩ ⟨120,8⟩ 4))))
private theorem c_111 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (753664) (671744) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (753664) (671744) (32768) (16384) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨73,-144⟩ 3) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨77,-160⟩ 5)) (.leaf ⟨80,18⟩ ⟨0,0⟩ ⟨122,-139⟩ 6)) (.splitX3 (.splitY3 (.leaf ⟨96,-6⟩ ⟨0,0⟩ ⟨71,-143⟩ 4) .skip) .skip))
private theorem c_113 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (753664) (704512) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨81,-160⟩ 4) (.leaf ⟨80,12⟩ ⟨0,0⟩ ⟨87,-143⟩ 5)) (.leaf ⟨23,36⟩ ⟨0,0⟩ ⟨106,-14⟩ 6)) (.splitX3 (.splitY3 (.leaf ⟨96,-6⟩ ⟨0,0⟩ ⟨80,-159⟩ 4) (.leaf ⟨80,8⟩ ⟨0,0⟩ ⟨81,-142⟩ 5)) .skip))
private theorem c_114 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (753664) (704512) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (753664) (704512) (32768) (16384) t_115 = true := combine_splitY2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY3 t_112 t_115
private theorem c_116 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (753664) (688128) (32768) (32768) t_116 = true := combine_splitY3 (by decide) c_112 c_115
private def t_117 : TwoVarTree := .splitX3 t_109 t_116
private theorem c_117 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (720896) (688128) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_109 c_116
private def t_118 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨67,130⟩ ⟨0,0⟩ ⟨128,2⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨28,-57⟩ 3) (.leaf ⟨112,22⟩ ⟨0,0⟩ ⟨89,-114⟩ 5)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨49,-118⟩ 3) .skip) .skip))) .skip)
private theorem c_118 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (720896) (688128) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (720896) (688128) (65536) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY2 t_104 t_119
private theorem c_120 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (720896) (688128) (65536) (32768) t_120 = true := combine_splitY2 (by decide) c_104 c_119
private def t_121 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 6) (.splitY3 (.leaf ⟨17,89⟩ ⟨0,0⟩ ⟨128,20⟩ 5) (.leaf ⟨10,47⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨46,-121⟩ 3) .skip) .skip))
private theorem c_121 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (688128) (737280) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,-121⟩ 6) (.splitY3 (.leaf ⟨48,14⟩ ⟨0,0⟩ ⟨49,-63⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨33,65⟩ ⟨0,0⟩ ⟨122,-16⟩ 5) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨11,-25⟩ 6)) (.splitX2 (.leaf ⟨96,6⟩ ⟨0,0⟩ ⟨89,-150⟩ 8) (.leaf ⟨33,64⟩ ⟨0,0⟩ ⟨128,-8⟩ 6))))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,-121⟩ 5) .skip))
private theorem c_122 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (688128) (737280) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY2 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (688128) (737280) (32768) (16384) t_123 = true := combine_splitY2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-122⟩ 4) (.leaf ⟨29,89⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨31,74⟩ ⟨0,0⟩ ⟨136,-8⟩ 5) (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨88,-151⟩ 6)) (.leaf ⟨80,-2⟩ ⟨0,0⟩ ⟨61,-148⟩ 4))) .skip)
private theorem c_124 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (688128) (770048) (32768) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY3 (.leaf ⟨34,87⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨37,76⟩ ⟨0,0⟩ ⟨144,-16⟩ 3) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨55,-168⟩ 3)) (.splitX3 (.leaf ⟨41,76⟩ ⟨0,0⟩ ⟨144,-26⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨41,61⟩ ⟨0,0⟩ ⟨128,-36⟩ 3) (.leaf ⟨80,-8⟩ ⟨0,0⟩ ⟨38,-151⟩ 3)) (.splitX3 (.leaf ⟨33,61⟩ ⟨0,0⟩ ⟨120,-30⟩ 3) (.leaf ⟨80,-10⟩ ⟨0,0⟩ ⟨33,-151⟩ 3)))))
private theorem c_125 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (671744) (770048) (16384) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨56,-4⟩ ⟨0,0⟩ ⟨38,-99⟩ 6) (.leaf ⟨80,-4⟩ ⟨0,0⟩ ⟨57,-148⟩ 5)) (.leaf ⟨33,54⟩ ⟨0,0⟩ ⟨138,-22⟩ 3))
private theorem c_126 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (704512) (770048) (16384) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX3 t_125 t_126
private theorem c_127 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (688128) (770048) (32768) (16384) t_127 = true := combine_splitX3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .skip
private theorem c_128 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (688128) (770048) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (688128) (770048) (32768) (16384) t_129 = true := combine_splitX2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitY2 t_124 t_129
private theorem c_130 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (688128) (770048) (32768) (16384) t_130 = true := combine_splitY2 (by decide) c_124 c_129
private def t_131 : TwoVarTree := .splitY3 t_123 t_130
private theorem c_131 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (688128) (753664) (32768) (32768) t_131 = true := combine_splitY3 (by decide) c_123 c_130
private def t_132 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨48,2⟩ ⟨0,0⟩ ⟨37,-73⟩ 4) (.leaf ⟨80,-2⟩ ⟨0,0⟩ ⟨65,-147⟩ 3)) (.leaf ⟨21,40⟩ ⟨0,0⟩ ⟨108,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨80,-8⟩ ⟨0,0⟩ ⟨46,-145⟩ 4) (.leaf ⟨80,16⟩ ⟨0,0⟩ ⟨107,-146⟩ 3)) (.leaf ⟨72,16⟩ ⟨0,0⟩ ⟨123,-157⟩ 3)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨33,-70⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨23,39⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) .skip)))
private theorem c_132 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (753664) (753664) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (720896) (753664) (65536) (32768) t_133 = true := combine_splitX3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .skip
private theorem c_134 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (720896) (753664) (65536) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitX2 t_133 t_134
private theorem c_135 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (720896) (753664) (65536) (32768) t_135 = true := combine_splitX2 (by decide) c_133 c_134
private def t_136 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨86,-137⟩ 4) (.leaf ⟨33,85⟩ ⟨0,0⟩ ⟨144,2⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨96,4⟩ ⟨0,0⟩ ⟨73,-149⟩ 5) (.leaf ⟨35,61⟩ ⟨0,0⟩ ⟨128,-10⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨56,-4⟩ ⟨0,0⟩ ⟨39,-99⟩ 6) (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨71,-133⟩ 6)) (.splitX2 (.leaf ⟨33,65⟩ ⟨0,0⟩ ⟨144,-6⟩ 6) (.leaf ⟨80,2⟩ ⟨0,0⟩ ⟨70,-141⟩ 6)))))
private theorem c_136 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (688128) (737280) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨28,4⟩ ⟨0,0⟩ ⟨21,-34⟩ 4) (.leaf ⟨8,85⟩ ⟨0,0⟩ ⟨128,36⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨96,24⟩ ⟨0,0⟩ ⟨101,-135⟩ 5) (.leaf ⟨39,61⟩ ⟨0,0⟩ ⟨128,-20⟩ 5)) .skip))
private theorem c_137 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (688128) (737280) (32768) (16384) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitX2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (688128) (737280) (32768) (16384) t_138 = true := combine_splitX2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨96,2⟩ ⟨0,0⟩ ⟨67,-137⟩ 4) (.splitY2 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨58,-153⟩ 4) (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨82,-153⟩ 5))) (.splitY3 (.splitY2 (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨78,-133⟩ 6) (.leaf ⟨9,31⟩ ⟨0,0⟩ ⟨64,12⟩ 6)) (.splitY2 (.leaf ⟨33,57⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨33,58⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_139 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (688128) (737280) (32768) (16384) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨96,2⟩ ⟨0,0⟩ ⟨67,-136⟩ 4) (.splitY2 (.leaf ⟨48,-3⟩ ⟨0,0⟩ ⟨30,-76⟩ 5) (.leaf ⟨34,73⟩ ⟨0,0⟩ ⟨144,0⟩ 5))) (.splitY3 (.splitY2 (.leaf ⟨56,8⟩ ⟨0,0⟩ ⟨59,-90⟩ 6) (.leaf ⟨19,62⟩ ⟨0,0⟩ ⟨128,22⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨16,57⟩ ⟨0,0⟩ ⟨120,16⟩ 6) .skip) (.leaf ⟨17,29⟩ ⟨0,0⟩ ⟨64,0⟩ 4))))
private theorem c_140 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (688128) (737280) (32768) (16384) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (688128) (737280) (32768) (16384) t_141 = true := combine_splitX2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitY2 t_138 t_141
private theorem c_142 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (737280) (32768) (16384) t_142 = true := combine_splitY2 (by decide) c_138 c_141
private def t_143 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨96,4⟩ ⟨0,0⟩ ⟨59,-154⟩ 5) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨20,-51⟩ 5)) (.splitX2 (.leaf ⟨15,37⟩ ⟨0,0⟩ ⟨72,-4⟩ 5) (.leaf ⟨31,74⟩ ⟨0,0⟩ ⟨144,-8⟩ 6)))
private theorem c_143 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (671744) (761856) (16384) (8192) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨68,-171⟩ 3) (.leaf ⟨17,61⟩ ⟨0,0⟩ ⟨128,16⟩ 3)) (.splitX3 (.leaf ⟨96,6⟩ ⟨0,0⟩ ⟨61,-171⟩ 3) (.leaf ⟨18,61⟩ ⟨0,0⟩ ⟨128,8⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨13,62⟩ ⟨0,0⟩ ⟨128,8⟩ 3) (.leaf ⟨3,62⟩ ⟨0,0⟩ ⟨128,38⟩ 3)) (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 3) (.leaf ⟨3,31⟩ ⟨0,0⟩ ⟨64,18⟩ 3))))
private theorem c_144 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (671744) (778240) (16384) (8192) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitY3 t_143 t_144
private theorem c_145 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (671744) (770048) (16384) (16384) t_145 = true := combine_splitY3 (by decide) c_143 c_144
private def t_146 : TwoVarTree := (.splitY3 (.leaf ⟨31,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨17,54⟩ ⟨0,0⟩ ⟨142,16⟩ 4))
private theorem c_146 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (704512) (770048) (16384) (16384) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := .splitX3 t_145 t_146
private theorem c_147 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (688128) (770048) (32768) (16384) t_147 = true := combine_splitX3 (by decide) c_145 c_146
private def t_148 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨78,-153⟩ 6) .skip)) .skip) .skip)
private theorem c_148 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (688128) (770048) (32768) (16384) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitX2 t_147 t_148
private theorem c_149 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (688128) (770048) (32768) (16384) t_149 = true := combine_splitX2 (by decide) c_147 c_148
private def t_150 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨32,59⟩ ⟨0,0⟩ ⟨128,-10⟩ 7) (.leaf ⟨80,-6⟩ ⟨0,0⟩ ⟨46,-145⟩ 6)) (.splitX2 (.leaf ⟨24,59⟩ ⟨0,0⟩ ⟨128,-2⟩ 6) (.leaf ⟨25,59⟩ ⟨0,0⟩ ⟨128,-2⟩ 7)))
private theorem c_150 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (671744) (761856) (16384) (8192) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨14,20⟩ ⟨1,0⟩ ⟨134,-18⟩ 3) (.leaf ⟨16,14⟩ ⟨1,0⟩ ⟨120,-16⟩ 4)) (.splitX3 (.leaf ⟨17,18⟩ ⟨1,0⟩ ⟨130,-16⟩ 4) (.leaf ⟨13,19⟩ ⟨1,0⟩ ⟨112,-2⟩ 8))) (.splitX2 (.leaf ⟨19,62⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨10,31⟩ ⟨0,0⟩ ⟨64,0⟩ 5)))
private theorem c_151 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (671744) (778240) (16384) (8192) t_151 = true := by decide +kernel
private def t_152 : TwoVarTree := .splitY3 t_150 t_151
private theorem c_152 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (671744) (770048) (16384) (16384) t_152 = true := combine_splitY3 (by decide) c_150 c_151
private def t_153 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨9,18⟩ ⟨0,0⟩ ⟨46,-4⟩ 5) (.leaf ⟨9,22⟩ ⟨0,0⟩ ⟨58,-2⟩ 5)) (.leaf ⟨17,39⟩ ⟨0,0⟩ ⟨120,-4⟩ 3))
private theorem c_153 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (704512) (770048) (16384) (16384) t_153 = true := by decide +kernel
private def t_154 : TwoVarTree := .splitX3 t_152 t_153
private theorem c_154 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (688128) (770048) (32768) (16384) t_154 = true := combine_splitX3 (by decide) c_152 c_153
private def t_155 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,59⟩ ⟨0,0⟩ ⟨112,18⟩ 6) .skip) (.splitX2 (.leaf ⟨27,59⟩ ⟨0,0⟩ ⟨128,-12⟩ 6) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨10,31⟩ ⟨0,0⟩ ⟨64,0⟩ 5) .skip))) .skip)
private theorem c_155 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (688128) (770048) (32768) (16384) t_155 = true := by decide +kernel
private def t_156 : TwoVarTree := .splitX2 t_154 t_155
private theorem c_156 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (688128) (770048) (32768) (16384) t_156 = true := combine_splitX2 (by decide) c_154 c_155
private def t_157 : TwoVarTree := .splitY2 t_149 t_156
private theorem c_157 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (770048) (32768) (16384) t_157 = true := combine_splitY2 (by decide) c_149 c_156
private def t_158 : TwoVarTree := .splitY3 t_142 t_157
private theorem c_158 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (753664) (32768) (32768) t_158 = true := combine_splitY3 (by decide) c_142 c_157
private def t_159 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨80,12⟩ ⟨0,0⟩ ⟨93,-144⟩ 4) (.leaf ⟨12,22⟩ ⟨0,0⟩ ⟨63,-3⟩ 3)) (.leaf ⟨21,41⟩ ⟨0,0⟩ ⟨144,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,19⟩ ⟨0,0⟩ ⟨50,0⟩ 5) (.leaf ⟨12,18⟩ ⟨0,0⟩ ⟨59,-10⟩ 3)) (.leaf ⟨12,23⟩ ⟨0,0⟩ ⟨96,6⟩ 3)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨7,39⟩ ⟨0,0⟩ ⟨116,28⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,38⟩ ⟨0,0⟩ ⟨136,8⟩ 4) .skip) .skip)))
private theorem c_159 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (753664) (753664) (32768) (32768) t_159 = true := by decide +kernel
private def t_160 : TwoVarTree := .splitX3 t_158 t_159
private theorem c_160 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (720896) (753664) (65536) (32768) t_160 = true := combine_splitX3 (by decide) c_158 c_159
private def t_161 : TwoVarTree := .skip
private theorem c_161 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (720896) (753664) (65536) (32768) t_161 = true := by decide +kernel
private def t_162 : TwoVarTree := .splitX2 t_160 t_161
private theorem c_162 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (720896) (753664) (65536) (32768) t_162 = true := combine_splitX2 (by decide) c_160 c_161
private def t_163 : TwoVarTree := .splitY2 t_135 t_162
private theorem c_163 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (720896) (753664) (65536) (32768) t_163 = true := combine_splitY2 (by decide) c_135 c_162
private def t_164 : TwoVarTree := .splitY3 t_120 t_163
private theorem c_164 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (720896) (720896) (65536) (65536) t_164 = true := combine_splitY3 (by decide) c_120 c_163
private def t_165 : TwoVarTree := .splitX3 t_89 t_164
private theorem c_165 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (655360) (720896) (131072) (65536) t_165 = true := combine_splitX3 (by decide) c_89 c_164
private def t_166 : TwoVarTree := .splitY3 t_20 t_165
private theorem c_166 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (655360) (655360) (131072) (131072) t_166 = true := combine_splitY3 (by decide) c_20 c_165
private def t_167 : TwoVarTree := .skip
private theorem c_167 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (655360) (655360) (131072) (131072) t_167 = true := by decide +kernel
private def t_168 : TwoVarTree := .splitX2 t_166 t_167
private theorem c_168 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (655360) (655360) (131072) (131072) t_168 = true := combine_splitX2 (by decide) c_166 c_167

def s3_tree_37 : TwoVarTree := t_168
theorem s3_cert_37 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (655360) (655360) (131072) (131072) s3_tree_37 = true := c_168

end DualSmale
