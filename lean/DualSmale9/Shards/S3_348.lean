import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))))
private theorem c_0 : checkTwoVarTree true (589824) (557056) (65536) (32768) (65536) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨10,17⟩ ⟨56,0⟩ ⟨0,0⟩ 3) .skip))))))
private theorem c_1 : checkTwoVarTree true (557056) (622592) (32768) (32768) (65536) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_2 : checkTwoVarTree true (622592) (606208) (32768) (16384) (65536) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨61,-112⟩ ⟨0,0⟩ 4)) (.leaf ⟨23,33⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_3 : checkTwoVarTree true (622592) (606208) (32768) (16384) (32768) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨24,31⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨25,27⟩ ⟨160,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨56,-16⟩ ⟨59,-143⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨23,33⟩ ⟨184,16⟩ ⟨0,0⟩ 4) (.leaf ⟨24,33⟩ ⟨188,16⟩ ⟨0,0⟩ 5)))))
private theorem c_4 : checkTwoVarTree true (622592) (606208) (32768) (16384) (98304) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (622592) (606208) (32768) (16384) (65536) (884736) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (622592) (606208) (32768) (16384) (65536) (851968) (65536) (65536) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_7 : checkTwoVarTree true (622592) (638976) (32768) (16384) (65536) (819200) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨6,7⟩ ⟨47,-2⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨60,2⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨19,18⟩ ⟨80,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨22,33⟩ ⟨202,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,17⟩ ⟨128,8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨12,19⟩ ⟨116,4⟩ ⟨0,0⟩ 4) (.leaf ⟨13,19⟩ ⟨136,16⟩ ⟨0,0⟩ 2)))))
private theorem c_8 : checkTwoVarTree true (606208) (638976) (16384) (16384) (32768) (884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.leaf ⟨15,16⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,5⟩ ⟨37,-3⟩ ⟨0,0⟩ 2))
private theorem c_9 : checkTwoVarTree true (638976) (638976) (16384) (16384) (32768) (884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (622592) (638976) (32768) (16384) (32768) (884736) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨25,35⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨60,2⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨58,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨19,20⟩ ⟨100,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨12,19⟩ ⟨120,8⟩ ⟨0,0⟩ 4) (.leaf ⟨13,19⟩ ⟨128,12⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 .skip (.leaf ⟨12,19⟩ ⟨132,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨14,19⟩ ⟨132,8⟩ ⟨0,0⟩ 2)))))
private theorem c_11 : checkTwoVarTree true (606208) (638976) (16384) (16384) (98304) (884736) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨35,43⟩ ⟨168,0⟩ ⟨0,0⟩ 1) (.leaf ⟨15,18⟩ ⟨116,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨10,10⟩ ⟨72,-3⟩ ⟨0,0⟩ 3))
private theorem c_12 : checkTwoVarTree true (638976) (638976) (16384) (16384) (98304) (884736) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (622592) (638976) (32768) (16384) (98304) (884736) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX3 t_10 t_13
private theorem c_14 : checkTwoVarTree true (622592) (638976) (32768) (16384) (65536) (884736) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (622592) (638976) (32768) (16384) (65536) (851968) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := .splitY2 t_6 t_15
private theorem c_16 : checkTwoVarTree true (622592) (622592) (32768) (32768) (65536) (851968) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_6 c_15
private def t_17 : TwoVarTree := .splitX2 t_1 t_16
private theorem c_17 : checkTwoVarTree true (589824) (622592) (65536) (32768) (65536) (851968) (65536) (65536) t_17 = true := combine_splitX2 (by decide) c_1 c_16
private def t_18 : TwoVarTree := .splitY2 t_0 t_17
private theorem c_18 : checkTwoVarTree true (589824) (589824) (65536) (65536) (65536) (851968) (65536) (65536) t_18 = true := combine_splitY2 (by decide) c_0 c_17
private def t_19 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨192,16⟩ ⟨0,0⟩ ⟨2,-5⟩ 7))
private theorem c_19 : checkTwoVarTree true (589824) (589824) (65536) (65536) (196608) (819200) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-2,-31⟩ 5) .skip)))))
private theorem c_20 : checkTwoVarTree true (589824) (557056) (65536) (32768) (163840) (884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨28,-1⟩ ⟨0,0⟩ ⟨0,-12⟩ 4) .skip)) .skip)
private theorem c_21 : checkTwoVarTree true (557056) (622592) (32768) (32768) (163840) (884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨64,0⟩ ⟨22,-41⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨35,49⟩ ⟨176,16⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨35,34⟩ ⟨152,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨20,21⟩ ⟨130,-2⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨20,21⟩ ⟨130,0⟩ ⟨0,0⟩ 2))))))
private theorem c_22 : checkTwoVarTree true (622592) (606208) (32768) (16384) (163840) (884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨25,33⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨19,18⟩ ⟨100,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨14,19⟩ ⟨128,8⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨14,19⟩ ⟨128,8⟩ ⟨0,0⟩ 3)))))
private theorem c_23 : checkTwoVarTree true (606208) (638976) (16384) (16384) (163840) (884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨35,33⟩ ⟨168,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨20,19⟩ ⟨136,-8⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨5,6⟩ ⟨38,0⟩ ⟨0,0⟩ 3) (.leaf ⟨20,19⟩ ⟨128,-8⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨10,12⟩ ⟨57,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨36,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨10,10⟩ ⟨71,-4⟩ ⟨0,0⟩ 2))))
private theorem c_24 : checkTwoVarTree true (638976) (638976) (16384) (16384) (163840) (884736) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (622592) (638976) (32768) (16384) (163840) (884736) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (622592) (622592) (32768) (32768) (163840) (884736) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (589824) (622592) (65536) (32768) (163840) (884736) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY2 t_20 t_27
private theorem c_28 : checkTwoVarTree true (589824) (589824) (65536) (65536) (163840) (884736) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-31⟩ 3) .skip) .skip))
private theorem c_29 : checkTwoVarTree true (589824) (557056) (65536) (32768) (229376) (884736) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-3,-55⟩ 2) .skip) .skip) .skip)
private theorem c_30 : checkTwoVarTree true (557056) (622592) (32768) (32768) (229376) (884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-2,-53⟩ 5)) .skip) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨35,49⟩ ⟨176,16⟩ ⟨0,0⟩ 2) (.leaf ⟨35,33⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨35,34⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨35,34⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_31 : checkTwoVarTree true (622592) (606208) (32768) (16384) (229376) (884736) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨25,33⟩ ⟨152,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨19,35⟩ ⟨144,24⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨19,20⟩ ⟨112,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨19,20⟩ ⟨112,-10⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_32 : checkTwoVarTree true (606208) (638976) (16384) (16384) (229376) (884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨20,35⟩ ⟨140,24⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨20,19⟩ ⟨126,-12⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨20,19⟩ ⟨128,-10⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨10,11⟩ ⟨57,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,5⟩ ⟨35,-2⟩ ⟨0,0⟩ 8) (.splitX2 (.leaf ⟨19,20⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨73,0⟩ ⟨0,0⟩ 2)))))
private theorem c_33 : checkTwoVarTree true (638976) (638976) (16384) (16384) (229376) (884736) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (622592) (638976) (32768) (16384) (229376) (884736) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (622592) (622592) (32768) (32768) (229376) (884736) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (589824) (622592) (65536) (32768) (229376) (884736) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitY2 t_29 t_36
private theorem c_37 : checkTwoVarTree true (589824) (589824) (65536) (65536) (229376) (884736) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := .splitX3 t_28 t_37
private theorem c_38 : checkTwoVarTree true (589824) (589824) (65536) (65536) (196608) (884736) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_28 c_37
private def t_39 : TwoVarTree := .splitY3 t_19 t_38
private theorem c_39 : checkTwoVarTree true (589824) (589824) (65536) (65536) (196608) (851968) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_19 c_38
private def t_40 : TwoVarTree := .splitX3 t_18 t_39
private theorem c_40 : checkTwoVarTree true (589824) (589824) (65536) (65536) (131072) (851968) (131072) (65536) t_40 = true := combine_splitX3 (by decide) c_18 c_39
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨128,0⟩ ⟨79,-100⟩ ⟨0,0⟩ 3))))
private theorem c_41 : checkTwoVarTree true (688128) (540672) (32768) (16384) (65536) (851968) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨69,-108⟩ ⟨0,0⟩ 5) (.leaf ⟨39,44⟩ ⟨192,16⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨64,0⟩ ⟨36,-53⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨71,-106⟩ ⟨0,0⟩ 8)) (.leaf ⟨39,44⟩ ⟨184,16⟩ ⟨0,0⟩ 3))))
private theorem c_42 : checkTwoVarTree true (688128) (573440) (32768) (16384) (65536) (851968) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (688128) (557056) (32768) (32768) (65536) (851968) (65536) (65536) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨85,-96⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨41,26⟩ ⟨120,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨88,-4⟩ ⟨137,-128⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨51,47⟩ ⟨40,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨40,-2⟩ ⟨79,-75⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨41,32⟩ ⟨148,-8⟩ ⟨0,0⟩ 1) (.leaf ⟨21,18⟩ ⟨68,0⟩ ⟨0,0⟩ 1)))))
private theorem c_44 : checkTwoVarTree true (753664) (557056) (32768) (32768) (65536) (851968) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (720896) (557056) (65536) (32768) (65536) (851968) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_46 : checkTwoVarTree true (688128) (540672) (32768) (16384) (196608) (819200) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨-1,-17⟩ 5) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨64,0⟩ ⟨41,-49⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨49,50⟩ ⟨52,0⟩ ⟨0,0⟩ 1) (.leaf ⟨39,40⟩ ⟨164,0⟩ ⟨0,0⟩ 3))))
private theorem c_47 : checkTwoVarTree true (688128) (540672) (32768) (16384) (163840) (884736) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-30⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨21,-24⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨39,38⟩ ⟨144,0⟩ ⟨11,-10⟩ 2)) .skip))))
private theorem c_48 : checkTwoVarTree true (688128) (540672) (32768) (16384) (229376) (884736) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (688128) (540672) (32768) (16384) (196608) (884736) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY3 t_46 t_49
private theorem c_50 : checkTwoVarTree true (688128) (540672) (32768) (16384) (196608) (851968) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_51 : checkTwoVarTree true (688128) (573440) (32768) (16384) (196608) (819200) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨184,-2⟩ ⟨33,-46⟩ ⟨-1,-33⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨37,43⟩ ⟨192,16⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨37,48⟩ ⟨152,16⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨21,30⟩ ⟨132,16⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨21,26⟩ ⟨116,8⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨39,31⟩ ⟨150,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨11,9⟩ ⟨46,-4⟩ ⟨0,0⟩ 2)))
private theorem c_52 : checkTwoVarTree true (688128) (573440) (32768) (16384) (163840) (884736) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨37,39⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨37,32⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨21,22⟩ ⟨108,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_53 : checkTwoVarTree true (671744) (573440) (16384) (16384) (229376) (884736) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨39,47⟩ ⟨136,16⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨39,39⟩ ⟨158,0⟩ ⟨12,-10⟩ 7) (.splitX2 .skip (.leaf ⟨88,4⟩ ⟨165,-164⟩ ⟨3,-32⟩ 4)))) (.splitY3 (.leaf ⟨39,36⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨11,7⟩ ⟨44,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨11,7⟩ ⟨45,-8⟩ ⟨0,0⟩ 2))))
private theorem c_54 : checkTwoVarTree true (704512) (573440) (16384) (16384) (229376) (884736) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (688128) (573440) (32768) (16384) (229376) (884736) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (688128) (573440) (32768) (16384) (196608) (884736) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY3 t_51 t_56
private theorem c_57 : checkTwoVarTree true (688128) (573440) (32768) (16384) (196608) (851968) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .splitY2 t_50 t_57
private theorem c_58 : checkTwoVarTree true (688128) (557056) (32768) (32768) (196608) (851968) (65536) (65536) t_58 = true := combine_splitY2 (by decide) c_50 c_57
private def t_59 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨41,46⟩ ⟨152,14⟩ ⟨0,0⟩ 2) (.leaf ⟨21,17⟩ ⟨60,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨88,0⟩ ⟨112,-93⟩ ⟨1,-7⟩ 1) (.splitX3 (.leaf ⟨41,37⟩ ⟨124,0⟩ ⟨11,-11⟩ 3) (.leaf ⟨41,29⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨41,30⟩ ⟨136,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨21,17⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))
private theorem c_59 : checkTwoVarTree true (753664) (540672) (32768) (16384) (196608) (851968) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.leaf ⟨86,77⟩ ⟨136,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨41,31⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨31,37⟩ ⟨120,20⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.leaf ⟨23,25⟩ ⟨96,8⟩ ⟨0,0⟩ 2) (.leaf ⟨23,22⟩ ⟨96,2⟩ ⟨0,0⟩ 2)) (.leaf ⟨24,19⟩ ⟨80,-4⟩ ⟨0,0⟩ 2))))
private theorem c_60 : checkTwoVarTree true (753664) (573440) (32768) (16384) (196608) (851968) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (753664) (557056) (32768) (32768) (196608) (851968) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX2 t_58 t_61
private theorem c_62 : checkTwoVarTree true (720896) (557056) (65536) (32768) (196608) (851968) (65536) (65536) t_62 = true := combine_splitX2 (by decide) c_58 c_61
private def t_63 : TwoVarTree := .splitX3 t_45 t_62
private theorem c_63 : checkTwoVarTree true (720896) (557056) (65536) (32768) (131072) (851968) (131072) (65536) t_63 = true := combine_splitX3 (by decide) c_45 c_62
private def t_64 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨21,27⟩ ⟨136,8⟩ ⟨0,0⟩ 3) (.leaf ⟨22,21⟩ ⟨112,-2⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨21,22⟩ ⟨116,0⟩ ⟨0,0⟩ 2) (.leaf ⟨21,27⟩ ⟨136,8⟩ ⟨0,0⟩ 2)) (.leaf ⟨22,17⟩ ⟨100,-8⟩ ⟨0,0⟩ 2))))
private theorem c_64 : checkTwoVarTree true (688128) (606208) (32768) (16384) (65536) (851968) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.leaf ⟨24,0⟩ ⟨24,-25⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨21,20⟩ ⟨132,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨11,11⟩ ⟨64,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨21,20⟩ ⟨128,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨60,0⟩ ⟨0,0⟩ 2))))
private theorem c_65 : checkTwoVarTree true (688128) (638976) (32768) (16384) (65536) (851968) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (688128) (622592) (32768) (32768) (65536) (851968) (65536) (65536) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨112,0⟩ ⟨106,-93⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨23,19⟩ ⟨92,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨23,21⟩ ⟨92,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨23,21⟩ ⟨48,0⟩ ⟨0,0⟩ 1) (.leaf ⟨23,20⟩ ⟨108,0⟩ ⟨0,0⟩ 3)))
private theorem c_67 : checkTwoVarTree true (753664) (622592) (32768) (32768) (65536) (851968) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (720896) (622592) (65536) (32768) (65536) (851968) (65536) (65536) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨75,-104⟩ ⟨0,0⟩ 2)
private theorem c_69 : checkTwoVarTree true (688128) (606208) (32768) (16384) (196608) (819200) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨48,0⟩ ⟨88,-97⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨21,18⟩ ⟨108,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨21,18⟩ ⟨108,-8⟩ ⟨0,0⟩ 2))) (.leaf ⟨21,15⟩ ⟨104,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨22,21⟩ ⟨108,0⟩ ⟨0,0⟩ 2))
private theorem c_70 : checkTwoVarTree true (688128) (606208) (32768) (16384) (163840) (884736) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨37,33⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨21,22⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨21,20⟩ ⟨112,-4⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨37,36⟩ ⟨146,0⟩ ⟨12,-9⟩ 3) (.splitX3 (.leaf ⟨21,23⟩ ⟨128,4⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨20,21⟩ ⟨120,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨21,23⟩ ⟨124,0⟩ ⟨0,0⟩ 2)))))
private theorem c_71 : checkTwoVarTree true (671744) (606208) (16384) (16384) (229376) (884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨39,41⟩ ⟨144,4⟩ ⟨0,0⟩ 1) (.leaf ⟨11,11⟩ ⟨58,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨22,21⟩ ⟨114,0⟩ ⟨0,0⟩ 2))
private theorem c_72 : checkTwoVarTree true (704512) (606208) (16384) (16384) (229376) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (688128) (606208) (32768) (16384) (229376) (884736) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX3 t_70 t_73
private theorem c_74 : checkTwoVarTree true (688128) (606208) (32768) (16384) (196608) (884736) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := .splitY3 t_69 t_74
private theorem c_75 : checkTwoVarTree true (688128) (606208) (32768) (16384) (196608) (851968) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_69 c_74
private def t_76 : TwoVarTree := (.leaf ⟨38,51⟩ ⟨136,16⟩ ⟨0,0⟩ 2)
private theorem c_76 : checkTwoVarTree true (688128) (638976) (32768) (16384) (196608) (819200) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨21,23⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨21,18⟩ ⟨120,-14⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨60,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨21,35⟩ ⟨128,28⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨21,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨21,19⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨21,20⟩ ⟨128,-8⟩ ⟨0,0⟩ 5)) (.leaf ⟨22,21⟩ ⟨122,0⟩ ⟨0,0⟩ 3)))
private theorem c_77 : checkTwoVarTree true (688128) (638976) (32768) (16384) (196608) (884736) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (688128) (638976) (32768) (16384) (196608) (851968) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (688128) (622592) (32768) (32768) (196608) (851968) (65536) (65536) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitY3 (.leaf ⟨69,54⟩ ⟨126,-8⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨23,18⟩ ⟨92,-8⟩ ⟨0,0⟩ 1) (.leaf ⟨12,9⟩ ⟨43,-2⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨23,22⟩ ⟨104,2⟩ ⟨0,0⟩ 2) (.leaf ⟨12,11⟩ ⟨48,2⟩ ⟨0,0⟩ 1))))
private theorem c_80 : checkTwoVarTree true (753664) (606208) (32768) (16384) (196608) (851968) (65536) (65536) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.leaf ⟨42,37⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨23,21⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨23,21⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,7⟩ ⟨34,0⟩ ⟨0,0⟩ 1))))
private theorem c_81 : checkTwoVarTree true (753664) (638976) (32768) (16384) (196608) (851968) (65536) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (753664) (622592) (32768) (32768) (196608) (851968) (65536) (65536) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (720896) (622592) (65536) (32768) (196608) (851968) (65536) (65536) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitX3 t_68 t_83
private theorem c_84 : checkTwoVarTree true (720896) (622592) (65536) (32768) (131072) (851968) (131072) (65536) t_84 = true := combine_splitX3 (by decide) c_68 c_83
private def t_85 : TwoVarTree := .splitY2 t_63 t_84
private theorem c_85 : checkTwoVarTree true (720896) (589824) (65536) (65536) (131072) (851968) (131072) (65536) t_85 = true := combine_splitY2 (by decide) c_63 c_84
private def t_86 : TwoVarTree := .splitX2 t_40 t_85
private theorem c_86 : checkTwoVarTree true (655360) (589824) (131072) (65536) (131072) (851968) (131072) (65536) t_86 = true := combine_splitX2 (by decide) c_40 c_85

def s3_tree_348 : TwoVarTree := t_86
theorem s3_cert_348 : checkTwoVarTree true (655360) (589824) (131072) (65536) (131072) (851968) (131072) (65536) s3_tree_348 = true := c_86

end DualSmale
