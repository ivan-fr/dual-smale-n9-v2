import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-917504) (917504) (131072) (131072) (786432) (-786432) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (655360) (-983040) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (-753664) (819200) (32768) (32768) (589824) (-851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,31⟩ 3) (.leaf ⟨0,1⟩ ⟨108,4⟩ ⟨-1,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨120,-16⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨0,1⟩ ⟨112,-10⟩ ⟨-1,-1⟩ 8))) .skip)
private theorem c_3 : checkTwoVarTree false (-704512) (802816) (16384) (16384) (557056) (-884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,63⟩ 3) (.leaf ⟨136,-18⟩ ⟨0,0⟩ ⟨27,93⟩ 4)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,20⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,12⟩ ⟨-1,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨118,-10⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨124,-2⟩ ⟨0,0⟩ ⟨19,63⟩ 3) (.leaf ⟨36,0⟩ ⟨0,0⟩ ⟨5,16⟩ 3)))))
private theorem c_4 : checkTwoVarTree false (-671744) (794624) (16384) (8192) (557056) (-884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,63⟩ 4) (.leaf ⟨140,-18⟩ ⟨0,0⟩ ⟨27,93⟩ 4)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,20⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-4⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨110,-4⟩ ⟨-1,-1⟩ 5) (.leaf ⟨36,-1⟩ ⟨0,0⟩ ⟨5,16⟩ 3)) (.leaf ⟨0,0⟩ ⟨116,-6⟩ ⟨-1,-1⟩ 4)))))
private theorem c_5 : checkTwoVarTree false (-671744) (811008) (16384) (8192) (557056) (-884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-671744) (802816) (16384) (16384) (557056) (-884736) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (557056) (-884736) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,61⟩ 3) .skip)) .skip) (.splitY3 .skip (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨22,61⟩ 5) .skip)))
private theorem c_8 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (622592) (-884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (589824) (-884736) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-60⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) .skip)
private theorem c_10 : checkTwoVarTree false (-704512) (802816) (16384) (16384) (557056) (-819200) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-2,0⟩ ⟨92,42⟩ ⟨0,-1⟩ 5) (.leaf ⟨108,-10⟩ ⟨0,0⟩ ⟨13,41⟩ 4)) (.leaf ⟨-2,0⟩ ⟨100,28⟩ ⟨0,-1⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨-2,0⟩ ⟨98,50⟩ ⟨0,-1⟩ 3) (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨13,41⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)))
private theorem c_11 : checkTwoVarTree false (-671744) (802816) (16384) (16384) (557056) (-819200) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (557056) (-819200) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨124,-16⟩ ⟨-1,-1⟩ 4)) (.leaf ⟨120,-16⟩ ⟨0,0⟩ ⟨27,61⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨84,-72⟩ ⟨-1,0⟩ 3) (.leaf ⟨48,-8⟩ ⟨0,0⟩ ⟨9,19⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,38⟩ 3) (.leaf ⟨122,-20⟩ ⟨0,0⟩ ⟨27,61⟩ 3)) (.splitX3 (.leaf ⟨140,-4⟩ ⟨0,0⟩ ⟨17,42⟩ 2) (.leaf ⟨54,-2⟩ ⟨0,0⟩ ⟨9,19⟩ 5))))
private theorem c_13 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (622592) (-819200) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (589824) (-819200) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_9 t_14
private theorem c_15 : checkTwoVarTree false (-688128) (802816) (32768) (16384) (589824) (-851968) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree false (-688128) (835584) (32768) (16384) (589824) (-851968) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-688128) (819200) (32768) (32768) (589824) (-851968) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_2 t_17
private theorem c_18 : checkTwoVarTree false (-720896) (819200) (65536) (32768) (589824) (-851968) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_2 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree false (-720896) (884736) (65536) (32768) (589824) (-851968) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-720896) (851968) (65536) (65536) (589824) (-851968) (65536) (65536) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨55,-210⟩ ⟨0,1⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,64⟩ 7) (.splitY3 (.leaf ⟨112,-2⟩ ⟨0,0⟩ ⟨14,63⟩ 3) (.leaf ⟨136,-6⟩ ⟨0,0⟩ ⟨15,65⟩ 3)))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨9,31⟩ 3))
private theorem c_21 : checkTwoVarTree false (-622592) (819200) (32768) (32768) (557056) (-901120) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,20⟩ 4)
private theorem c_22 : checkTwoVarTree false (-622592) (819200) (32768) (32768) (540672) (-868352) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,-2⟩ ⟨0,0⟩ ⟨19,63⟩ 3) (.leaf ⟨140,28⟩ ⟨0,0⟩ ⟨3,66⟩ 3)) (.splitY3 .skip (.leaf ⟨94,0⟩ ⟨0,0⟩ ⟨13,39⟩ 4)))
private theorem c_23 : checkTwoVarTree false (-622592) (802816) (32768) (16384) (573440) (-868352) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨19,63⟩ 2) (.leaf ⟨140,20⟩ ⟨0,0⟩ ⟨1,66⟩ 3)) (.leaf ⟨0,0⟩ ⟨118,12⟩ ⟨-1,-1⟩ 5)) (.splitY3 (.leaf ⟨134,-2⟩ ⟨0,0⟩ ⟨19,64⟩ 3) (.leaf ⟨108,14⟩ ⟨0,0⟩ ⟨1,50⟩ 3))) (.splitX2 .skip (.leaf ⟨36,-2⟩ ⟨0,0⟩ ⟨5,16⟩ 6))) (.splitY3 (.leaf ⟨140,0⟩ ⟨0,0⟩ ⟨19,64⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨4,13⟩ 3)))
private theorem c_24 : checkTwoVarTree false (-622592) (835584) (32768) (16384) (573440) (-868352) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-622592) (819200) (32768) (32768) (573440) (-868352) (16384) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX3 t_22 t_25
private theorem c_26 : checkTwoVarTree false (-622592) (819200) (32768) (32768) (557056) (-868352) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitY3 t_21 t_26
private theorem c_27 : checkTwoVarTree false (-622592) (819200) (32768) (32768) (557056) (-884736) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨138,-12⟩ ⟨0,0⟩ ⟨16,65⟩ 3)) .skip)) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,41⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,39⟩ 6)))
private theorem c_28 : checkTwoVarTree false (-557056) (819200) (32768) (32768) (557056) (-884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (557056) (-884736) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨120,-20⟩ ⟨0,0⟩ ⟨15,64⟩ 8) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨17,62⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,41⟩ 3) (.leaf ⟨144,32⟩ ⟨0,0⟩ ⟨1,66⟩ 7))) .skip)) .skip)
private theorem c_30 : checkTwoVarTree false (-622592) (884736) (32768) (32768) (557056) (-884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨200,56⟩ ⟨1,1⟩ ⟨0,9⟩ 3) (.splitX2 (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨14,65⟩ 7) (.leaf ⟨218,50⟩ ⟨1,1⟩ ⟨1,3⟩ 2))) (.leaf ⟨-38,-173⟩ ⟨0,0⟩ ⟨96,-32⟩ 6)) (.leaf ⟨218,50⟩ ⟨1,1⟩ ⟨1,3⟩ 3))
private theorem c_31 : checkTwoVarTree false (-557056) (884736) (32768) (32768) (557056) (-884736) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (557056) (-884736) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_29 t_32
private theorem c_33 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (557056) (-884736) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,62⟩ 6) .skip)) (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨30,-89⟩ ⟨0,0⟩ ⟨48,2⟩ 5)) .skip))) (.splitX2 (.splitY2 (.splitX2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨128,-10⟩ ⟨0,0⟩ ⟨22,63⟩ 4) .skip))) .skip) (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨54,-153⟩ ⟨0,0⟩ ⟨80,4⟩ 5) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨22,63⟩ 5)) .skip))))
private theorem c_34 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (622592) (-884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (589824) (-884736) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨7,25⟩ 2) (.leaf ⟨60,-8⟩ ⟨0,0⟩ ⟨7,21⟩ 5)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,13⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨100,0⟩ ⟨0,0⟩ ⟨7,25⟩ 2) (.leaf ⟨47,11⟩ ⟨0,0⟩ ⟨0,16⟩ 4)) (.leaf ⟨122,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) .skip)) .skip) (.leaf ⟨144,-28⟩ ⟨1,0⟩ ⟨5,6⟩ 3)))
private theorem c_36 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (557056) (-819200) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,39⟩ 4) (.leaf ⟨72,-2⟩ ⟨0,0⟩ ⟨14,31⟩ 5)) (.splitX3 (.leaf ⟨84,-2⟩ ⟨0,0⟩ ⟨9,24⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,39⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,39⟩ 3) (.leaf ⟨128,12⟩ ⟨0,0⟩ ⟨17,54⟩ 4)) (.splitX3 (.leaf ⟨152,-24⟩ ⟨1,0⟩ ⟨6,7⟩ 2) (.leaf ⟨160,-58⟩ ⟨1,0⟩ ⟨12,7⟩ 4))))
private theorem c_37 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (622592) (-819200) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨15,39⟩ 5) (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨8,19⟩ 3)) (.splitX3 (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨9,24⟩ 2) (.leaf ⟨126,-4⟩ ⟨0,0⟩ ⟨18,39⟩ 4)))) .skip) (.splitY3 (.leaf ⟨136,-48⟩ ⟨1,0⟩ ⟨7,5⟩ 4) (.splitX3 (.leaf ⟨160,-16⟩ ⟨1,0⟩ ⟨6,12⟩ 2) (.leaf ⟨156,-56⟩ ⟨1,0⟩ ⟨9,5⟩ 2))))
private theorem c_38 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (622592) (-819200) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (622592) (-819200) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_36 t_39
private theorem c_40 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (589824) (-819200) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY3 t_35 t_40
private theorem c_41 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (589824) (-851968) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitX2 t_20 t_41
private theorem c_42 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (589824) (-851968) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_20 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY3 .skip (.splitY2 (.splitX3 (.splitY3 .skip (.splitX3 (.leaf ⟨136,30⟩ ⟨0,0⟩ ⟨12,67⟩ 4) (.leaf ⟨108,14⟩ ⟨0,0⟩ ⟨15,63⟩ 3))) .skip) .skip))) .skip) (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨49,18⟩ ⟨0,0⟩ ⟨0,24⟩ 4) (.leaf ⟨15,2⟩ ⟨0,0⟩ ⟨2,8⟩ 3))) (.splitY3 .skip (.splitX3 (.leaf ⟨52,17⟩ ⟨0,0⟩ ⟨0,24⟩ 4) .skip))) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨5,9⟩ 5)) .skip) (.splitY3 .skip (.leaf ⟨154,-32⟩ ⟨1,0⟩ ⟨18,20⟩ 4)))) .skip)))
private theorem c_43 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (720896) (-851968) (65536) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (655360) (-851968) (131072) (65536) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_1 t_44
private theorem c_45 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (655360) (-917504) (131072) (131072) t_45 = true := combine_splitY3 (by decide) c_1 c_44
private def t_46 : TwoVarTree := .skip
private theorem c_46 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (917504) (-917504) (131072) (131072) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (786432) (-917504) (262144) (131072) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨192,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨198,-4⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_48 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (589824) (-720896) (65536) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,41⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,22⟩ 3)) (.splitY3 (.leaf ⟨25,-76⟩ ⟨0,0⟩ ⟨48,-2⟩ 5) (.splitX3 (.leaf ⟨32,2⟩ ⟨0,0⟩ ⟨5,13⟩ 2) (.leaf ⟨20,-41⟩ ⟨0,0⟩ ⟨24,0⟩ 2)))) .skip) (.splitX3 (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨7,11⟩ 4) (.splitY3 (.leaf ⟨64,8⟩ ⟨0,0⟩ ⟨9,20⟩ 6) (.leaf ⟨26,0⟩ ⟨0,0⟩ ⟨4,5⟩ 3))))) .skip)
private theorem c_49 : checkTwoVarTree false (-720896) (851968) (65536) (65536) (720896) (-720896) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨43,18⟩ ⟨0,0⟩ ⟨0,16⟩ 3) (.leaf ⟨53,27⟩ ⟨0,0⟩ ⟨0,24⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,22⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨144,-6⟩ ⟨0,0⟩ ⟨22,39⟩ 3) (.leaf ⟨19,9⟩ ⟨0,0⟩ ⟨0,8⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,22⟩ 3)))
private theorem c_50 : checkTwoVarTree false (-589824) (819200) (65536) (32768) (688128) (-753664) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨7,13⟩ 3) (.leaf ⟨112,-10⟩ ⟨0,0⟩ ⟨22,37⟩ 2)) (.leaf ⟨128,-16⟩ ⟨1,0⟩ ⟨11,10⟩ 3)) .skip) (.leaf ⟨174,-38⟩ ⟨1,0⟩ ⟨9,8⟩ 4))
private theorem c_51 : checkTwoVarTree false (-589824) (884736) (65536) (32768) (688128) (-753664) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (688128) (-753664) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨90,-151⟩ ⟨0,0⟩ ⟨96,8⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,39⟩ 2)) (.splitY3 .skip (.leaf ⟨108,8⟩ ⟨0,0⟩ ⟨17,39⟩ 5))) (.splitX2 (.splitY3 (.leaf ⟨134,12⟩ ⟨0,0⟩ ⟨23,63⟩ 5) (.leaf ⟨142,-22⟩ ⟨1,0⟩ ⟨21,16⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,39⟩ 5)))
private theorem c_53 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (753664) (-753664) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (720896) (-753664) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 (.leaf ⟨90,0⟩ ⟨0,0⟩ ⟨7,12⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨4,5⟩ 5) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨4,5⟩ 5)) (.splitX2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨4,5⟩ 6) (.leaf ⟨170,16⟩ ⟨1,0⟩ ⟨14,18⟩ 5))))
private theorem c_55 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (720896) (-688128) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree false (-589824) (851968) (65536) (65536) (720896) (-720896) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_49 t_56
private theorem c_57 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (720896) (-720896) (65536) (65536) t_57 = true := combine_splitX2 (by decide) c_49 c_56
private def t_58 : TwoVarTree := .splitX3 t_48 t_57
private theorem c_58 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (655360) (-720896) (131072) (65536) t_58 = true := combine_splitX3 (by decide) c_48 c_57
private def t_59 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_59 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (655360) (-589824) (131072) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (655360) (-655360) (131072) (131072) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨130,-2⟩ ⟨0,0⟩ ⟨35,59⟩ 3) (.leaf ⟨102,-165⟩ ⟨0,0⟩ ⟨80,0⟩ 2))) .skip)) .skip) (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,36⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,37⟩ 5)) .skip))) .skip)
private theorem c_61 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (917504) (-720896) (131072) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,21⟩ 2) (.leaf ⟨121,-147⟩ ⟨0,0⟩ ⟨80,0⟩ 3)) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,9⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨118,-16⟩ ⟨0,0⟩ ⟨19,19⟩ 5) (.leaf ⟨154,-161⟩ ⟨0,0⟩ ⟨72,2⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,9⟩ 4))) .skip)
private theorem c_62 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (917504) (-589824) (131072) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (917504) (-655360) (131072) (131072) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_60 t_63
private theorem c_64 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (786432) (-655360) (262144) (131072) t_64 = true := combine_splitX3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitY3 t_47 t_64
private theorem c_65 : checkTwoVarTree false (-655360) (851968) (131072) (65536) (786432) (-786432) (262144) (262144) t_65 = true := combine_splitY3 (by decide) c_47 c_64
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree false (-655360) (983040) (131072) (65536) (786432) (-786432) (262144) (262144) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-655360) (917504) (131072) (131072) (786432) (-786432) (262144) (262144) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_0 t_67
private theorem c_68 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (786432) (-786432) (262144) (262144) t_68 = true := combine_splitX2 (by decide) c_0 c_67

def s2_tree_72 : TwoVarTree := t_68
theorem s2_cert_72 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (786432) (-786432) (262144) (262144) s2_tree_72 = true := c_68

end DualSmale
