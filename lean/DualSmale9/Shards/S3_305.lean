import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨74,-105⟩ ⟨0,0⟩ 2) .skip))))) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_0 : checkTwoVarTree true (589824) (557056) (65536) (32768) (-196608) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨29,-57⟩ ⟨0,0⟩ 2))))) .skip) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨28,53⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip))))))
private theorem c_1 : checkTwoVarTree true (557056) (622592) (32768) (32768) (-196608) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-196608) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨38,75⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip)) (.splitY2 (.splitY3 (.leaf ⟨35,48⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip) (.splitY3 (.leaf ⟨17,26⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨64,0⟩ ⟨32,-52⟩ ⟨-3,-7⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨11,15⟩ ⟨56,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨21,33⟩ ⟨152,16⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨20,19⟩ ⟨196,-16⟩ ⟨2,-3⟩ 5) (.leaf ⟨7,10⟩ ⟨80,8⟩ ⟨1,-1⟩ 7))))))
private theorem c_3 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-196608) (884736) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-196608) (851968) (65536) (65536) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_5 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-196608) (819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨65,-110⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨63,-111⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨9,13⟩ ⟨96,4⟩ ⟨0,-1⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨18,22⟩ ⟨192,-4⟩ ⟨1,-4⟩ 2)) (.leaf ⟨10,16⟩ ⟨148,18⟩ ⟨1,-2⟩ 3))) (.splitY3 (.leaf ⟨9,10⟩ ⟨96,0⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨9,16⟩ ⟨160,18⟩ ⟨1,-2⟩ 3) (.leaf ⟨13,18⟩ ⟨192,8⟩ ⟨1,-2⟩ 3)))))
private theorem c_6 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-229376) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨22,31⟩ ⟨160,0⟩ ⟨1,-2⟩ 3) .skip) (.splitY3 (.leaf ⟨21,33⟩ ⟨160,0⟩ ⟨0,0⟩ 8) (.splitX3 (.splitX2 .skip (.leaf ⟨10,13⟩ ⟨124,-2⟩ ⟨1,-3⟩ 2)) (.splitX2 .skip (.leaf ⟨9,10⟩ ⟨112,-8⟩ ⟨1,-2⟩ 2)))))
private theorem c_7 : checkTwoVarTree true (606208) (638976) (16384) (16384) (-163840) (884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,9⟩ ⟨56,2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,9⟩ ⟨68,16⟩ ⟨1,-1⟩ 2) (.leaf ⟨10,9⟩ ⟨104,-8⟩ ⟨0,-1⟩ 2)) (.leaf ⟨10,9⟩ ⟨92,-16⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨14,19⟩ ⟨136,8⟩ ⟨0,0⟩ 2) (.leaf ⟨7,11⟩ ⟨90,6⟩ ⟨1,-2⟩ 3)))
private theorem c_8 : checkTwoVarTree true (638976) (638976) (16384) (16384) (-163840) (884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-163840) (884736) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX3 t_6 t_9
private theorem c_10 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-196608) (884736) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitY3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-196608) (851968) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY2 t_4 t_11
private theorem c_12 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-196608) (851968) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_4 c_11
private def t_13 : TwoVarTree := .splitX2 t_1 t_12
private theorem c_13 : checkTwoVarTree true (589824) (622592) (65536) (32768) (-196608) (851968) (65536) (65536) t_13 = true := combine_splitX2 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .splitY2 t_0 t_13
private theorem c_14 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-196608) (851968) (65536) (65536) t_14 = true := combine_splitY2 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_15 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-65536) (819200) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))
private theorem c_16 : checkTwoVarTree true (589824) (557056) (65536) (32768) (-98304) (884736) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨30,55⟩ ⟨176,0⟩ ⟨0,0⟩ 5) .skip))))
private theorem c_17 : checkTwoVarTree true (557056) (622592) (32768) (32768) (-98304) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-15⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨11,13⟩ ⟨90,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨96,-20⟩ ⟨56,-129⟩ ⟨-9,-14⟩ 3))) (.splitY3 (.leaf ⟨52,0⟩ ⟨73,-105⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨10,9⟩ ⟨80,-12⟩ ⟨0,-1⟩ 3) (.leaf ⟨20,19⟩ ⟨160,-16⟩ ⟨1,-2⟩ 4)))))
private theorem c_18 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-98304) (884736) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨23,32⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨48,-8⟩ ⟨0,-1⟩ 2)) (.splitX2 .skip (.leaf ⟨5,5⟩ ⟨44,-8⟩ ⟨0,-1⟩ 2)))) (.splitY3 (.leaf ⟨32,0⟩ ⟨73,-99⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,11⟩ ⟨128,-26⟩ ⟨1,-4⟩ 5) (.leaf ⟨5,5⟩ ⟨48,-8⟩ ⟨0,-1⟩ 4))))
private theorem c_19 : checkTwoVarTree true (606208) (638976) (16384) (16384) (-98304) (884736) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨20,0⟩ ⟨42,-53⟩ ⟨0,0⟩ 2) (.leaf ⟨10,9⟩ ⟨88,-8⟩ ⟨1,-2⟩ 4)) (.leaf ⟨14,19⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_20 : checkTwoVarTree true (638976) (638976) (16384) (16384) (-98304) (884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-98304) (884736) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-98304) (884736) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitX2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (589824) (622592) (65536) (32768) (-98304) (884736) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .splitY2 t_16 t_23
private theorem c_24 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-98304) (884736) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))
private theorem c_25 : checkTwoVarTree true (589824) (557056) (65536) (32768) (-32768) (884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)
private theorem c_26 : checkTwoVarTree true (557056) (622592) (32768) (32768) (-32768) (884736) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨59,-114⟩ ⟨0,0⟩ 4) (.leaf ⟨22,33⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_27 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-32768) (884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨32,0⟩ ⟨81,-117⟩ ⟨0,-2⟩ 3)) (.leaf ⟨64,0⟩ ⟨25,-59⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨52,0⟩ ⟨83,-125⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨22,33⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨48,-119⟩ ⟨0,0⟩ 4)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨55,-115⟩ ⟨0,0⟩ 3) (.leaf ⟨14,19⟩ ⟨136,8⟩ ⟨0,0⟩ 3)))
private theorem c_28 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-32768) (884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-32768) (884736) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (589824) (622592) (65536) (32768) (-32768) (884736) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY2 t_25 t_30
private theorem c_31 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-32768) (884736) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitX3 t_24 t_31
private theorem c_32 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-65536) (884736) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_24 c_31
private def t_33 : TwoVarTree := .splitY3 t_15 t_32
private theorem c_33 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-65536) (851968) (65536) (65536) t_33 = true := combine_splitY3 (by decide) c_15 c_32
private def t_34 : TwoVarTree := .splitX3 t_14 t_33
private theorem c_34 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-131072) (851968) (131072) (65536) t_34 = true := combine_splitX3 (by decide) c_14 c_33
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨27,28⟩ ⟨152,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨67,-109⟩ ⟨0,0⟩ 2))))) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 2) (.leaf ⟨27,28⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))))
private theorem c_35 : checkTwoVarTree true (688128) (540672) (32768) (16384) (-196608) (851968) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_36 : checkTwoVarTree true (688128) (573440) (32768) (16384) (-196608) (819200) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨35,48⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨20,31⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitX3 .skip (.leaf ⟨19,26⟩ ⟨192,16⟩ ⟨1,-2⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨26,27⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨23,25⟩ ⟨164,-16⟩ ⟨0,-2⟩ 2) (.leaf ⟨18,20⟩ ⟨142,0⟩ ⟨0,-1⟩ 2))) (.leaf ⟨13,15⟩ ⟨110,0⟩ ⟨0,-1⟩ 4)))
private theorem c_37 : checkTwoVarTree true (688128) (573440) (32768) (16384) (-229376) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨63,-112⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨27,32⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨128,-10⟩ ⟨68,-123⟩ ⟨-9,-14⟩ 4) (.leaf ⟨21,32⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) (.splitY2 (.leaf ⟨13,15⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨17,17⟩ ⟨124,0⟩ ⟨0,0⟩ 3)))
private theorem c_38 : checkTwoVarTree true (688128) (573440) (32768) (16384) (-163840) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (688128) (573440) (32768) (16384) (-196608) (884736) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (688128) (573440) (32768) (16384) (-196608) (851968) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY2 t_35 t_40
private theorem c_41 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-196608) (851968) (65536) (65536) t_41 = true := combine_splitY2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨16,0⟩ ⟨49,-56⟩ ⟨0,0⟩ 7) (.leaf ⟨17,16⟩ ⟨132,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,8⟩ ⟨76,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨23,17⟩ ⟨110,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨24,25⟩ ⟨120,8⟩ ⟨0,0⟩ 2))))
private theorem c_42 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-196608) (851968) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨68,0⟩ ⟨105,-92⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨11,12⟩ ⟨94,4⟩ ⟨0,0⟩ 4) (.leaf ⟨11,10⟩ ⟨78,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨23,26⟩ ⟨154,12⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨32,0⟩ ⟨0,0⟩ 1))))
private theorem c_43 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-196608) (851968) (65536) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-196608) (851968) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-196608) (851968) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_46 : checkTwoVarTree true (688128) (540672) (32768) (16384) (-65536) (851968) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨65,-110⟩ ⟨0,0⟩ 2) (.leaf ⟨27,29⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨67,-109⟩ ⟨0,0⟩ 3) (.leaf ⟨32,0⟩ ⟨76,-81⟩ ⟨0,0⟩ 2))))
private theorem c_47 : checkTwoVarTree true (688128) (573440) (32768) (16384) (-65536) (851968) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-65536) (851968) (65536) (65536) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨81,-99⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨83,-98⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨16,0⟩ ⟨5,-5⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨78,-101⟩ ⟨0,0⟩ 4) (.leaf ⟨9,-1⟩ ⟨18,-20⟩ ⟨0,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-65536) (851968) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-65536) (851968) (65536) (65536) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_45 t_50
private theorem c_51 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-131072) (851968) (131072) (65536) t_51 = true := combine_splitX3 (by decide) c_45 c_50
private def t_52 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨78,-101⟩ ⟨0,0⟩ 2)
private theorem c_52 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-196608) (819200) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨16,0⟩ ⟨47,-58⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨18,19⟩ ⟨164,-18⟩ ⟨0,-2⟩ 3) (.leaf ⟨13,16⟩ ⟨104,0⟩ ⟨1,-2⟩ 2))) (.splitY3 (.leaf ⟨7,9⟩ ⟨66,4⟩ ⟨0,0⟩ 3) (.leaf ⟨12,15⟩ ⟨130,8⟩ ⟨1,-2⟩ 4))) (.splitY2 (.leaf ⟨10,11⟩ ⟨86,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨15,16⟩ ⟨156,0⟩ ⟨0,0⟩ 4)))
private theorem c_53 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-229376) (884736) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨18,0⟩ ⟨47,-51⟩ ⟨0,0⟩ 2) (.leaf ⟨10,9⟩ ⟨84,-4⟩ ⟨1,-1⟩ 4)) (.splitY3 (.leaf ⟨21,23⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨96,0⟩ ⟨1,-1⟩ 3))) (.leaf ⟨10,9⟩ ⟨80,0⟩ ⟨0,0⟩ 4))
private theorem c_54 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-163840) (884736) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-196608) (884736) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_52 t_55
private theorem c_56 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-196608) (851968) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨76,-103⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨13,18⟩ ⟨176,16⟩ ⟨1,-1⟩ 5) (.leaf ⟨10,13⟩ ⟨132,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨13,19⟩ ⟨152,18⟩ ⟨0,0⟩ 5) (.leaf ⟨8,9⟩ ⟨86,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨10,9⟩ ⟨88,0⟩ ⟨0,0⟩ 2))))
private theorem c_57 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-196608) (851968) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-196608) (851968) (65536) (65536) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY3 (.leaf ⟨42,39⟩ ⟨144,4⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨11,11⟩ ⟨100,2⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨84,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨11,11⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.leaf ⟨24,21⟩ ⟨142,0⟩ ⟨0,0⟩ 1))))
private theorem c_59 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-196608) (851968) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.leaf ⟨23,20⟩ ⟨92,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨11,11⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,9⟩ ⟨92,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨11,9⟩ ⟨78,0⟩ ⟨0,0⟩ 2)))
private theorem c_60 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-196608) (851968) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-196608) (851968) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX2 t_58 t_61
private theorem c_62 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-196608) (851968) (65536) (65536) t_62 = true := combine_splitX2 (by decide) c_58 c_61
private def t_63 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨32,0⟩ ⟨99,-116⟩ ⟨0,0⟩ 7) (.leaf ⟨7,7⟩ ⟨54,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨22,21⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨21,17⟩ ⟨120,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨22,19⟩ ⟨118,-8⟩ ⟨0,0⟩ 2))))
private theorem c_63 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-65536) (851968) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.leaf ⟨38,43⟩ ⟨120,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨10,9⟩ ⟨78,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨10,9⟩ ⟨72,-2⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨21,20⟩ ⟨148,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨11,10⟩ ⟨66,-4⟩ ⟨0,0⟩ 2))))
private theorem c_64 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-65536) (851968) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-65536) (851968) (65536) (65536) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨92,0⟩ ⟨104,-93⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨23,19⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨23,21⟩ ⟨104,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨41,39⟩ ⟨104,0⟩ ⟨0,0⟩ 1) (.leaf ⟨23,20⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_66 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-65536) (851968) (65536) (65536) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-65536) (851968) (65536) (65536) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_62 t_67
private theorem c_68 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-131072) (851968) (131072) (65536) t_68 = true := combine_splitX3 (by decide) c_62 c_67
private def t_69 : TwoVarTree := .splitY2 t_51 t_68
private theorem c_69 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-131072) (851968) (131072) (65536) t_69 = true := combine_splitY2 (by decide) c_51 c_68
private def t_70 : TwoVarTree := .splitX2 t_34 t_69
private theorem c_70 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-131072) (851968) (131072) (65536) t_70 = true := combine_splitX2 (by decide) c_34 c_69

def s3_tree_305 : TwoVarTree := t_70
theorem s3_cert_305 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-131072) (851968) (131072) (65536) s3_tree_305 = true := c_70

end DualSmale
