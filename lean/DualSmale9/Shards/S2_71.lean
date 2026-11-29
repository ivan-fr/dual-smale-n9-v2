import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-983040) (589824) (65536) (65536) (655360) (-655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))))
private theorem c_1 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (589824) (-753664) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_2 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (589824) (-688128) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (589824) (-720896) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_4 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (589824) (-720896) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (589824) (-720896) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,14⟩ 6) (.splitY3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,41⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨24,0⟩ ⟨0,0⟩ ⟨5,10⟩ 3))) (.splitX3 (.leaf ⟨126,0⟩ ⟨0,0⟩ ⟨19,44⟩ 2) (.leaf ⟨23,-2⟩ ⟨0,0⟩ ⟨5,10⟩ 3))) (.leaf ⟨84,-8⟩ ⟨0,0⟩ ⟨12,25⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_6 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (589824) (-720896) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_7 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (557056) (-753664) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,41⟩ 7) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨49,-2⟩ ⟨0,0⟩ ⟨10,20⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨12,25⟩ 2)))
private theorem c_8 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (622592) (-753664) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (589824) (-753664) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_10 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (589824) (-688128) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (589824) (-720896) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (589824) (-720896) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitX2 t_5 t_12
private theorem c_13 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (589824) (-720896) (65536) (65536) t_13 = true := combine_splitX2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))
private theorem c_14 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (688128) (-753664) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,65⟩ 3) (.leaf ⟨124,-4⟩ ⟨0,0⟩ ⟨33,93⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨120,-12⟩ ⟨0,0⟩ ⟨30,65⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,65⟩ 3) (.leaf ⟨124,2⟩ ⟨0,0⟩ ⟨27,93⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,65⟩ 3))))
private theorem c_15 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (688128) (-753664) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (688128) (-753664) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 7) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨144,-16⟩ ⟨0,0⟩ ⟨53,93⟩ 3) .skip)) (.splitY3 (.splitX3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨43,120⟩ 3) .skip) (.splitX3 (.leaf ⟨136,12⟩ ⟨0,0⟩ ⟨33,93⟩ 3) (.leaf ⟨71,-127⟩ ⟨0,0⟩ ⟨128,8⟩ 2)))))
private theorem c_17 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (753664) (-753664) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (720896) (-753664) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,23⟩ 3)
private theorem c_19 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (688128) (-688128) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨94,10⟩ ⟨-1,-1⟩ 6) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,61⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,63⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,62⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,39⟩ 2))))
private theorem c_20 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (753664) (-688128) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (720896) (-688128) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_18 t_21
private theorem c_22 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (720896) (-720896) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨104,-40⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,1⟩ ⟨94,0⟩ ⟨-1,-1⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨96,12⟩ ⟨-1,-1⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨96,8⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨104,-40⟩ ⟨-1,0⟩ 5))))
private theorem c_23 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (688128) (-753664) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨144,-10⟩ ⟨0,0⟩ ⟨53,121⟩ 3) .skip) (.splitX3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨41,93⟩ 3) (.leaf ⟨79,-127⟩ ⟨0,0⟩ ⟨128,16⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,28⟩ ⟨-1,-1⟩ 4) .skip) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨18,47⟩ 4) (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨37,88⟩ 2)))))
private theorem c_24 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (753664) (-753664) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (720896) (-753664) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,23⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,65⟩ 3) (.leaf ⟨74,-4⟩ ⟨0,0⟩ ⟨23,46⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,39⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨92,4⟩ ⟨-1,-1⟩ 3) (.leaf ⟨10,0⟩ ⟨0,0⟩ ⟨3,6⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,39⟩ 2)))))
private theorem c_26 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (720896) (-688128) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (720896) (-720896) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_22 t_27
private theorem c_28 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (720896) (-720896) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,65⟩ 4) (.splitY2 .skip (.leaf ⟨36,-151⟩ ⟨0,0⟩ ⟨112,-4⟩ 5))) (.splitX3 (.leaf ⟨14,0⟩ ⟨0,0⟩ ⟨3,5⟩ 3) (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨13,33⟩ 4))) (.splitY3 .skip (.splitX3 (.leaf ⟨72,6⟩ ⟨0,0⟩ ⟨17,47⟩ 4) .skip)))
private theorem c_29 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (720896) (-753664) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,23⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨35,-175⟩ ⟨0,0⟩ ⟨96,-16⟩ 3) (.leaf ⟨60,-77⟩ ⟨0,0⟩ ⟨64,16⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,39⟩ 3)))
private theorem c_30 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (720896) (-688128) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (720896) (-720896) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX2 t_28 t_31
private theorem c_32 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (720896) (-720896) (65536) (65536) t_32 = true := combine_splitX2 (by decide) c_28 c_31
private def t_33 : TwoVarTree := .splitX3 t_13 t_32
private theorem c_33 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (655360) (-720896) (131072) (65536) t_33 = true := combine_splitX3 (by decide) c_13 c_32
private def t_34 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_34 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (655360) (-589824) (131072) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (655360) (-655360) (131072) (131072) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)
private theorem c_36 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (589824) (-720896) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,13⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_37 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (589824) (-720896) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨108,-8⟩ ⟨0,0⟩ ⟨20,41⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨100,-26⟩ ⟨-1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)))))
private theorem c_38 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (589824) (-753664) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_39 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (589824) (-688128) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (589824) (-720896) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_37 t_40
private theorem c_41 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (589824) (-720896) (65536) (65536) t_41 = true := combine_splitY2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitX2 t_36 t_41
private theorem c_42 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (589824) (-720896) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_36 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3))))
private theorem c_43 : checkTwoVarTree false (-884736) (606208) (32768) (16384) (720896) (-753664) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨96,10⟩ ⟨-1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨124,12⟩ ⟨-1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4))))
private theorem c_44 : checkTwoVarTree false (-884736) (606208) (32768) (16384) (720896) (-688128) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-884736) (606208) (32768) (16384) (720896) (-720896) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .skip
private theorem c_46 : checkTwoVarTree false (-884736) (638976) (32768) (16384) (720896) (-720896) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (720896) (-720896) (65536) (65536) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨118,8⟩ ⟨0,0⟩ ⟨15,66⟩ 5) (.leaf ⟨140,-2⟩ ⟨0,0⟩ ⟨27,95⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨102,-24⟩ ⟨-1,0⟩ 3) (.leaf ⟨66,2⟩ ⟨0,0⟩ ⟨11,33⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨120,8⟩ ⟨0,0⟩ ⟨15,66⟩ 5) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨27,95⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,41⟩ 6)))
private theorem c_48 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (688128) (-753664) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨122,8⟩ ⟨0,0⟩ ⟨15,66⟩ 5) (.leaf ⟨46,-159⟩ ⟨0,0⟩ ⟨112,0⟩ 4)) (.splitX3 (.leaf ⟨30,-1⟩ ⟨0,0⟩ ⟨6,10⟩ 2) (.leaf ⟨138,4⟩ ⟨0,0⟩ ⟨22,67⟩ 3)))
private theorem c_49 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (688128) (-753664) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (688128) (-753664) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨72,-139⟩ ⟨0,0⟩ ⟨128,20⟩ 3) .skip) (.splitX3 (.leaf ⟨56,-12⟩ ⟨0,0⟩ ⟨20,31⟩ 3) (.leaf ⟨104,-127⟩ ⟨0,0⟩ ⟨128,22⟩ 2)))
private theorem c_51 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (753664) (-753664) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (720896) (-753664) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,23⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨144,-4⟩ ⟨0,0⟩ ⟨29,66⟩ 3) (.leaf ⟨95,-154⟩ ⟨0,0⟩ ⟨112,16⟩ 3)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨5,10⟩ 3)))
private theorem c_53 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (720896) (-688128) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (720896) (-720896) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,67⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-30⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨124,32⟩ ⟨-1,-1⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,41⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨94,-44⟩ ⟨-1,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,41⟩ 4)))
private theorem c_55 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (688128) (-753664) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,10⟩ ⟨0,0⟩ ⟨15,67⟩ 4) (.leaf ⟨110,-16⟩ ⟨0,0⟩ ⟨34,63⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,41⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨132,12⟩ ⟨0,0⟩ ⟨15,67⟩ 4) (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨18,63⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,41⟩ 4)))
private theorem c_56 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (688128) (-753664) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (688128) (-753664) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨120,-4⟩ ⟨0,0⟩ ⟨34,91⟩ 3) .skip) (.splitX3 (.leaf ⟨52,2⟩ ⟨0,0⟩ ⟨10,31⟩ 2) (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨41,90⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4) .skip) (.splitX3 (.leaf ⟨0,1⟩ ⟨88,4⟩ ⟨-1,-1⟩ 3) (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨33,90⟩ 2))))
private theorem c_58 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (753664) (-753664) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨36,-139⟩ ⟨0,0⟩ ⟨112,-4⟩ 3) .skip) (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨14,31⟩ 3) (.leaf ⟨64,8⟩ ⟨0,0⟩ ⟨17,45⟩ 2)))
private theorem c_59 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (753664) (-753664) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (753664) (-753664) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_57 t_60
private theorem c_61 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (720896) (-753664) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,23⟩ 3)
private theorem c_62 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (688128) (-688128) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨14,33⟩ 3) (.leaf ⟨112,-2⟩ ⟨0,0⟩ ⟨30,61⟩ 2)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨5,10⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨96,-10⟩ ⟨-1,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨30,61⟩ 2)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨5,10⟩ 3)))
private theorem c_63 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (753664) (-688128) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨94,2⟩ ⟨0,0⟩ ⟨17,40⟩ 2) (.leaf ⟨61,-154⟩ ⟨0,0⟩ ⟨96,-8⟩ 2)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨5,10⟩ 3))
private theorem c_64 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (753664) (-688128) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (753664) (-688128) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_62 t_65
private theorem c_66 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (720896) (-688128) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_62 c_65
private def t_67 : TwoVarTree := .splitY3 t_61 t_66
private theorem c_67 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (720896) (-720896) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_61 c_66
private def t_68 : TwoVarTree := .splitY2 t_54 t_67
private theorem c_68 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (720896) (-720896) (65536) (65536) t_68 = true := combine_splitY2 (by decide) c_54 c_67
private def t_69 : TwoVarTree := .splitX2 t_47 t_68
private theorem c_69 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (720896) (-720896) (65536) (65536) t_69 = true := combine_splitX2 (by decide) c_47 c_68
private def t_70 : TwoVarTree := .splitX3 t_42 t_69
private theorem c_70 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (655360) (-720896) (131072) (65536) t_70 = true := combine_splitX3 (by decide) c_42 c_69
private def t_71 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_71 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (655360) (-589824) (131072) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (655360) (-655360) (131072) (131072) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_35 t_72
private theorem c_73 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (655360) (-655360) (131072) (131072) t_73 = true := combine_splitY2 (by decide) c_35 c_72
private def t_74 : TwoVarTree := .splitX2 t_0 t_73
private theorem c_74 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (655360) (-655360) (131072) (131072) t_74 = true := combine_splitX2 (by decide) c_0 c_73
private def t_75 : TwoVarTree := .skip
private theorem c_75 : checkTwoVarTree false (-983040) (720896) (65536) (65536) (655360) (-655360) (131072) (131072) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_76 : checkTwoVarTree false (-851968) (688128) (65536) (32768) (589824) (-720896) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .skip
private theorem c_77 : checkTwoVarTree false (-884736) (688128) (32768) (32768) (720896) (-720896) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨126,2⟩ ⟨0,0⟩ ⟨15,65⟩ 4) (.leaf ⟨106,2⟩ ⟨0,0⟩ ⟨18,63⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,21⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,2⟩ ⟨120,-12⟩ ⟨-1,-1⟩ 6) (.leaf ⟨56,2⟩ ⟨0,0⟩ ⟨9,32⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,21⟩ 3))))
private theorem c_78 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (688128) (-753664) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,89⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,61⟩ 3)) (.splitY3 (.leaf ⟨60,0⟩ ⟨0,0⟩ ⟨17,45⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,61⟩ 3))))
private theorem c_79 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (753664) (-753664) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (720896) (-753664) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,23⟩ 4) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨17,40⟩ 2) (.leaf ⟨124,-2⟩ ⟨0,0⟩ ⟨31,62⟩ 2)) (.leaf ⟨58,3⟩ ⟨0,0⟩ ⟨10,20⟩ 6)) (.splitY3 (.splitX3 (.leaf ⟨102,6⟩ ⟨0,0⟩ ⟨17,40⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,62⟩ 2)) (.leaf ⟨59,4⟩ ⟨0,0⟩ ⟨10,20⟩ 6)))))
private theorem c_81 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (720896) (-688128) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (720896) (-720896) (65536) (65536) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-32⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,24⟩ ⟨-1,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨96,16⟩ ⟨-1,-1⟩ 4)) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨60,4⟩ ⟨0,0⟩ ⟨15,45⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,62⟩ 3)) .skip)))
private theorem c_83 : checkTwoVarTree false (-819200) (704512) (32768) (16384) (720896) (-753664) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨120,14⟩ ⟨-1,-1⟩ 6) (.leaf ⟨64,-4⟩ ⟨0,0⟩ ⟨15,31⟩ 2)) (.leaf ⟨126,12⟩ ⟨0,0⟩ ⟨20,41⟩ 4)) .skip)))
private theorem c_84 : checkTwoVarTree false (-819200) (704512) (32768) (16384) (720896) (-688128) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree false (-819200) (704512) (32768) (16384) (720896) (-720896) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY2 t_82 t_85
private theorem c_86 : checkTwoVarTree false (-819200) (688128) (32768) (32768) (720896) (-720896) (65536) (65536) t_86 = true := combine_splitY2 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitX2 t_77 t_86
private theorem c_87 : checkTwoVarTree false (-851968) (688128) (65536) (32768) (720896) (-720896) (65536) (65536) t_87 = true := combine_splitX2 (by decide) c_77 c_86
private def t_88 : TwoVarTree := .splitX3 t_76 t_87
private theorem c_88 : checkTwoVarTree false (-851968) (688128) (65536) (32768) (655360) (-720896) (131072) (65536) t_88 = true := combine_splitX3 (by decide) c_76 c_87
private def t_89 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_89 : checkTwoVarTree false (-851968) (688128) (65536) (32768) (655360) (-589824) (131072) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY3 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-851968) (688128) (65536) (32768) (655360) (-655360) (131072) (131072) t_90 = true := combine_splitY3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree false (-851968) (753664) (65536) (32768) (655360) (-655360) (131072) (131072) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-851968) (720896) (65536) (65536) (655360) (-655360) (131072) (131072) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX2 t_75 t_92
private theorem c_93 : checkTwoVarTree false (-917504) (720896) (131072) (65536) (655360) (-655360) (131072) (131072) t_93 = true := combine_splitX2 (by decide) c_75 c_92
private def t_94 : TwoVarTree := .splitY2 t_74 t_93
private theorem c_94 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (655360) (-655360) (131072) (131072) t_94 = true := combine_splitY2 (by decide) c_74 c_93
private def t_95 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,13⟩ 2)
private theorem c_95 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (557056) (-753664) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨42,16⟩ ⟨0,0⟩ ⟨1,16⟩ 2) (.leaf ⟨25,10⟩ ⟨0,0⟩ ⟨0,12⟩ 3)) (.leaf ⟨25,11⟩ ⟨0,0⟩ ⟨0,8⟩ 3)) (.splitY3 .skip (.leaf ⟨104,-4⟩ ⟨0,0⟩ ⟨13,25⟩ 3)))
private theorem c_96 : checkTwoVarTree false (-720896) (557056) (65536) (32768) (622592) (-753664) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨84,0⟩ ⟨0,0⟩ ⟨11,25⟩ 2) (.leaf ⟨114,-4⟩ ⟨0,0⟩ ⟨20,41⟩ 3)) (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨0,2⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨30,13⟩ ⟨0,0⟩ ⟨0,8⟩ 2)))
private theorem c_97 : checkTwoVarTree false (-720896) (622592) (65536) (32768) (622592) (-753664) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (622592) (-753664) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX3 t_95 t_98
private theorem c_99 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (589824) (-753664) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_95 c_98
private def t_100 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_100 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (589824) (-688128) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (589824) (-720896) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨86,0⟩ ⟨0,0⟩ ⟨5,14⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_102 : checkTwoVarTree false (-589824) (589824) (65536) (65536) (589824) (-720896) (65536) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (589824) (-720896) (65536) (65536) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨5,14⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_104 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (589824) (-720896) (65536) (65536) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨120,4⟩ ⟨0,0⟩ ⟨5,14⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_105 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (589824) (-720896) (65536) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (589824) (-720896) (65536) (65536) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY2 t_103 t_106
private theorem c_107 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (589824) (-720896) (65536) (65536) t_107 = true := combine_splitY2 (by decide) c_103 c_106
private def t_108 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨22,11⟩ ⟨0,0⟩ ⟨0,10⟩ 2) .skip)) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨130,8⟩ ⟨0,0⟩ ⟨16,67⟩ 7) (.leaf ⟨136,10⟩ ⟨0,0⟩ ⟨16,67⟩ 5)) (.leaf ⟨52,-143⟩ ⟨0,0⟩ ⟨96,8⟩ 4)) (.splitX3 (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨24,41⟩ 2) (.leaf ⟨148,8⟩ ⟨0,0⟩ ⟨23,67⟩ 3))) (.splitY3 .skip (.splitX3 (.leaf ⟨136,-4⟩ ⟨0,0⟩ ⟨24,41⟩ 2) .skip)))) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨25,63⟩ 4) .skip)) .skip)))
private theorem c_108 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (720896) (-753664) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,39⟩ 3)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨24,11⟩ ⟨0,0⟩ ⟨0,12⟩ 3) (.leaf ⟨22,-51⟩ ⟨0,0⟩ ⟨32,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,40⟩ 5)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,40⟩ 6)))))
private theorem c_109 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (720896) (-688128) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (720896) (-720896) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_111 : checkTwoVarTree false (-589824) (589824) (65536) (65536) (720896) (-720896) (65536) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (720896) (-720896) (65536) (65536) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨74,7⟩ ⟨0,0⟩ ⟨8,34⟩ 5) (.leaf ⟨65,-157⟩ ⟨0,0⟩ ⟨96,8⟩ 4)) (.splitX3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨24,41⟩ 2) (.leaf ⟨25,12⟩ ⟨0,0⟩ ⟨0,12⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨26,11⟩ ⟨0,0⟩ ⟨0,12⟩ 5) .skip) (.splitX3 (.leaf ⟨84,0⟩ ⟨0,0⟩ ⟨13,23⟩ 2) (.leaf ⟨22,11⟩ ⟨0,0⟩ ⟨0,10⟩ 3))))
private theorem c_113 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (688128) (-753664) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨96,-22⟩ ⟨-1,-1⟩ 4) (.leaf ⟨124,8⟩ ⟨0,0⟩ ⟨18,65⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,41⟩ 2))) .skip)
private theorem c_114 : checkTwoVarTree false (-770048) (737280) (16384) (16384) (688128) (-753664) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨102,-12⟩ ⟨0,0⟩ ⟨21,38⟩ 3) (.leaf ⟨130,12⟩ ⟨0,0⟩ ⟨18,65⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨86,0⟩ ⟨0,0⟩ ⟨13,23⟩ 2) (.leaf ⟨108,16⟩ ⟨0,0⟩ ⟨14,41⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,-8⟩ ⟨-1,-1⟩ 5) (.leaf ⟨112,22⟩ ⟨0,0⟩ ⟨13,42⟩ 2))))
private theorem c_115 : checkTwoVarTree false (-737280) (737280) (16384) (16384) (688128) (-753664) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (688128) (-753664) (32768) (32768) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨110,-4⟩ ⟨0,0⟩ ⟨21,38⟩ 3) (.leaf ⟨130,2⟩ ⟨0,0⟩ ⟨18,65⟩ 3)) (.splitX3 (.leaf ⟨-1,2⟩ ⟨112,-28⟩ ⟨-1,-1⟩ 2) (.leaf ⟨132,-4⟩ ⟨0,0⟩ ⟨24,45⟩ 2))) .skip))
private theorem c_117 : checkTwoVarTree false (-753664) (770048) (32768) (16384) (688128) (-753664) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree false (-753664) (753664) (32768) (32768) (688128) (-753664) (32768) (32768) t_118 = true := combine_splitY2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨21,38⟩ 4) (.leaf ⟨100,-175⟩ ⟨0,0⟩ ⟨96,14⟩ 3)) (.splitX3 (.leaf ⟨15,-1⟩ ⟨0,0⟩ ⟨2,4⟩ 2) (.leaf ⟨39,20⟩ ⟨0,0⟩ ⟨0,16⟩ 3)))
private theorem c_119 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (688128) (-753664) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (688128) (-753664) (32768) (32768) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitY2 t_113 t_120
private theorem c_121 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (688128) (-753664) (32768) (32768) t_121 = true := combine_splitY2 (by decide) c_113 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨71,-147⟩ ⟨0,0⟩ ⟨112,14⟩ 3) .skip) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨13,31⟩ 8)) (.splitY3 .skip (.splitX3 (.leaf ⟨84,-169⟩ ⟨0,0⟩ ⟨96,8⟩ 3) .skip)))
private theorem c_122 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (753664) (-753664) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨78,0⟩ ⟨0,0⟩ ⟨16,47⟩ 2) .skip) (.splitX3 (.leaf ⟨136,6⟩ ⟨0,0⟩ ⟨25,64⟩ 3) (.leaf ⟨112,-2⟩ ⟨0,0⟩ ⟨33,61⟩ 2))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨74,-2⟩ ⟨0,0⟩ ⟨19,46⟩ 4) (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨26,63⟩ 8)) .skip))) (.splitY3 (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨11,31⟩ 2) .skip) (.splitX3 (.leaf ⟨150,8⟩ ⟨0,0⟩ ⟨25,65⟩ 3) (.leaf ⟨20,-37⟩ ⟨0,0⟩ ⟨24,0⟩ 2))))
private theorem c_123 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (753664) (-753664) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (753664) (-753664) (32768) (32768) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitX3 t_121 t_124
private theorem c_125 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (720896) (-753664) (65536) (32768) t_125 = true := combine_splitX3 (by decide) c_121 c_124
private def t_126 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_126 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (688128) (-688128) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,39⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,39⟩ 3) (.leaf ⟨55,6⟩ ⟨0,0⟩ ⟨8,16⟩ 7)))
private theorem c_127 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (753664) (-688128) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,39⟩ 3) (.leaf ⟨140,14⟩ ⟨0,0⟩ ⟨20,41⟩ 5)) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨106,2⟩ ⟨0,0⟩ ⟨18,39⟩ 4) (.leaf ⟨45,0⟩ ⟨0,0⟩ ⟨8,10⟩ 3)) .skip))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,39⟩ 3) (.leaf ⟨92,-8⟩ ⟨0,0⟩ ⟨17,20⟩ 4)))
private theorem c_128 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (753664) (-688128) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (753664) (-688128) (32768) (32768) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitX3 t_126 t_129
private theorem c_130 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (720896) (-688128) (65536) (32768) t_130 = true := combine_splitX3 (by decide) c_126 c_129
private def t_131 : TwoVarTree := .splitY3 t_125 t_130
private theorem c_131 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (720896) (-720896) (65536) (65536) t_131 = true := combine_splitY3 (by decide) c_125 c_130
private def t_132 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨88,-2⟩ ⟨0,0⟩ ⟨13,23⟩ 2) .skip)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨5,2⟩ ⟨0,0⟩ ⟨0,2⟩ 5) (.leaf ⟨76,8⟩ ⟨0,0⟩ ⟨10,33⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,22⟩ 3)) (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,11⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨25,11⟩ ⟨0,0⟩ ⟨0,12⟩ 3) .skip)) .skip)))
private theorem c_132 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (720896) (-753664) (65536) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,11⟩ 2) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨59,7⟩ ⟨0,0⟩ ⟨8,16⟩ 4)) .skip) (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,40⟩ 4) (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨17,20⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,23⟩ 4))))
private theorem c_133 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (720896) (-688128) (65536) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitY3 t_132 t_133
private theorem c_134 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (720896) (-720896) (65536) (65536) t_134 = true := combine_splitY3 (by decide) c_132 c_133
private def t_135 : TwoVarTree := .splitX2 t_131 t_134
private theorem c_135 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (720896) (-720896) (65536) (65536) t_135 = true := combine_splitX2 (by decide) c_131 c_134
private def t_136 : TwoVarTree := .splitY2 t_112 t_135
private theorem c_136 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (720896) (-720896) (65536) (65536) t_136 = true := combine_splitY2 (by decide) c_112 c_135
private def t_137 : TwoVarTree := .splitX3 t_107 t_136
private theorem c_137 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (655360) (-720896) (131072) (65536) t_137 = true := combine_splitX3 (by decide) c_107 c_136
private def t_138 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_138 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (655360) (-589824) (131072) (65536) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitY3 t_137 t_138
private theorem c_139 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (655360) (-655360) (131072) (131072) t_139 = true := combine_splitY3 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitX2 t_94 t_139
private theorem c_140 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (655360) (-655360) (131072) (131072) t_140 = true := combine_splitX2 (by decide) c_94 c_139
private def t_141 : TwoVarTree := .skip
private theorem c_141 : checkTwoVarTree false (-983040) (589824) (65536) (65536) (917504) (-655360) (131072) (131072) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := .skip
private theorem c_142 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (851968) (-753664) (65536) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨75,109⟩ 3) (.leaf ⟨130,0⟩ ⟨0,0⟩ ⟨57,86⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4))) (.splitY3 (.leaf ⟨134,0⟩ ⟨0,0⟩ ⟨68,113⟩ 3) (.leaf ⟨81,-121⟩ ⟨0,0⟩ ⟨112,0⟩ 4)))
private theorem c_143 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (819200) (-688128) (32768) (32768) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 3) .skip) (.splitY2 (.splitY3 (.leaf ⟨73,-114⟩ ⟨0,0⟩ ⟨128,8⟩ 3) (.leaf ⟨146,-8⟩ ⟨0,0⟩ ⟨65,87⟩ 3)) (.splitY3 (.leaf ⟨79,-114⟩ ⟨0,0⟩ ⟨128,12⟩ 3) (.leaf ⟨144,4⟩ ⟨0,0⟩ ⟨55,88⟩ 3))))
private theorem c_144 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (819200) (-688128) (32768) (32768) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitY2 t_143 t_144
private theorem c_145 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (819200) (-688128) (32768) (32768) t_145 = true := combine_splitY2 (by decide) c_143 c_144
private def t_146 : TwoVarTree := (.splitY3 .skip (.leaf ⟨144,4⟩ ⟨0,0⟩ ⟨57,87⟩ 5))
private theorem c_146 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (819200) (-688128) (32768) (32768) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := .splitX2 t_145 t_146
private theorem c_147 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (819200) (-688128) (32768) (32768) t_147 = true := combine_splitX2 (by decide) c_145 c_146
private def t_148 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨87,-114⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨148,4⟩ ⟨0,0⟩ ⟨55,88⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨112,18⟩ ⟨-1,-1⟩ 5)))) .skip) (.splitY3 (.leaf ⟨86,-129⟩ ⟨0,0⟩ ⟨128,8⟩ 4) (.leaf ⟨107,-136⟩ ⟨0,0⟩ ⟨112,10⟩ 4)))
private theorem c_148 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (819200) (-688128) (32768) (32768) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitY2 t_147 t_148
private theorem c_149 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (819200) (-688128) (32768) (32768) t_149 = true := combine_splitY2 (by decide) c_147 c_148
private def t_150 : TwoVarTree := .skip
private theorem c_150 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (884736) (-688128) (32768) (32768) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitX3 t_149 t_150
private theorem c_151 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (851968) (-688128) (65536) (32768) t_151 = true := combine_splitX3 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .splitY3 t_142 t_151
private theorem c_152 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (851968) (-720896) (65536) (65536) t_152 = true := combine_splitY3 (by decide) c_142 c_151
private def t_153 : TwoVarTree := .skip
private theorem c_153 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (983040) (-720896) (65536) (65536) t_153 = true := by decide +kernel
private def t_154 : TwoVarTree := .splitX3 t_152 t_153
private theorem c_154 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (917504) (-720896) (131072) (65536) t_154 = true := combine_splitX3 (by decide) c_152 c_153
private def t_155 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨110,-4⟩ ⟨0,0⟩ ⟨41,58⟩ 4) (.leaf ⟨108,-28⟩ ⟨0,0⟩ ⟨43,36⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8)) (.splitY3 (.leaf ⟨101,-148⟩ ⟨0,0⟩ ⟨112,6⟩ 4) (.leaf ⟨94,-2⟩ ⟨0,0⟩ ⟨27,36⟩ 3)))
private theorem c_155 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (819200) (-622592) (32768) (32768) t_155 = true := by decide +kernel
private def t_156 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4) .skip) (.splitY2 (.splitY3 (.leaf ⟨120,-6⟩ ⟨0,0⟩ ⟨41,59⟩ 3) (.leaf ⟨100,0⟩ ⟨0,0⟩ ⟨27,37⟩ 3)) (.splitY3 (.leaf ⟨124,-4⟩ ⟨0,0⟩ ⟨41,59⟩ 3) (.leaf ⟨102,0⟩ ⟨0,0⟩ ⟨27,37⟩ 3))))
private theorem c_156 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (819200) (-622592) (32768) (32768) t_156 = true := by decide +kernel
private def t_157 : TwoVarTree := .splitY2 t_155 t_156
private theorem c_157 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (819200) (-622592) (32768) (32768) t_157 = true := combine_splitY2 (by decide) c_155 c_156
private def t_158 : TwoVarTree := (.splitY3 (.leaf ⟨73,-148⟩ ⟨0,0⟩ ⟨96,-8⟩ 5) (.leaf ⟨11,0⟩ ⟨0,0⟩ ⟨3,4⟩ 6))
private theorem c_158 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (819200) (-622592) (32768) (32768) t_158 = true := by decide +kernel
private def t_159 : TwoVarTree := .splitX2 t_157 t_158
private theorem c_159 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (819200) (-622592) (32768) (32768) t_159 = true := combine_splitX2 (by decide) c_157 c_158
private def t_160 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨13,18⟩ 6)
private theorem c_160 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (819200) (-622592) (32768) (32768) t_160 = true := by decide +kernel
private def t_161 : TwoVarTree := .splitY2 t_159 t_160
private theorem c_161 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (819200) (-622592) (32768) (32768) t_161 = true := combine_splitY2 (by decide) c_159 c_160
private def t_162 : TwoVarTree := (.splitY2 (.leaf ⟨132,-2⟩ ⟨0,0⟩ ⟨72,79⟩ 8) (.leaf ⟨105,-116⟩ ⟨0,0⟩ ⟨112,4⟩ 5))
private theorem c_162 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (884736) (-622592) (32768) (32768) t_162 = true := by decide +kernel
private def t_163 : TwoVarTree := .splitX3 t_161 t_162
private theorem c_163 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (851968) (-622592) (65536) (32768) t_163 = true := combine_splitX3 (by decide) c_161 c_162
private def t_164 : TwoVarTree := (.splitX3 (.leaf ⟨100,0⟩ ⟨0,0⟩ ⟨21,19⟩ 7) (.leaf ⟨47,-49⟩ ⟨0,0⟩ ⟨32,0⟩ 4))
private theorem c_164 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (851968) (-557056) (65536) (32768) t_164 = true := by decide +kernel
private def t_165 : TwoVarTree := .splitY3 t_163 t_164
private theorem c_165 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (851968) (-589824) (65536) (65536) t_165 = true := combine_splitY3 (by decide) c_163 c_164
private def t_166 : TwoVarTree := .skip
private theorem c_166 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (983040) (-589824) (65536) (65536) t_166 = true := by decide +kernel
private def t_167 : TwoVarTree := .splitX3 t_165 t_166
private theorem c_167 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (917504) (-589824) (131072) (65536) t_167 = true := combine_splitX3 (by decide) c_165 c_166
private def t_168 : TwoVarTree := .splitY3 t_154 t_167
private theorem c_168 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (917504) (-655360) (131072) (131072) t_168 = true := combine_splitY3 (by decide) c_154 c_167
private def t_169 : TwoVarTree := .splitX2 t_141 t_168
private theorem c_169 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (917504) (-655360) (131072) (131072) t_169 = true := combine_splitX2 (by decide) c_141 c_168
private def t_170 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY3 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨134,-6⟩ ⟨0,0⟩ ⟨52,87⟩ 3) (.leaf ⟨87,-136⟩ ⟨0,0⟩ ⟨96,-4⟩ 3))) .skip) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨18,29⟩ 5) .skip)))) .skip) (.splitX3 (.splitX2 .skip (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,37⟩ 4) (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨47,53⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,37⟩ 4) (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨47,53⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip)) .skip))
private theorem c_170 : checkTwoVarTree false (-917504) (720896) (131072) (65536) (917504) (-655360) (131072) (131072) t_170 = true := by decide +kernel
private def t_171 : TwoVarTree := .splitY2 t_169 t_170
private theorem c_171 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (917504) (-655360) (131072) (131072) t_171 = true := combine_splitY2 (by decide) c_169 c_170
private def t_172 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨124,-135⟩ ⟨0,0⟩ ⟨112,16⟩ 4)) .skip)) .skip)) .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨144,-8⟩ ⟨0,0⟩ ⟨53,87⟩ 3) (.leaf ⟨108,-135⟩ ⟨0,0⟩ ⟨96,4⟩ 3)) .skip) (.splitX2 (.splitY3 (.leaf ⟨52,-4⟩ ⟨0,0⟩ ⟨17,29⟩ 3) (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨19,30⟩ 3)) (.splitY3 (.leaf ⟨39,-72⟩ ⟨0,0⟩ ⟨48,-2⟩ 3) (.leaf ⟨59,-85⟩ ⟨0,0⟩ ⟨48,2⟩ 3)))) .skip)) (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨20,-31⟩ ⟨0,0⟩ ⟨16,0⟩ 3)) .skip)) .skip)))) .skip)
private theorem c_172 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (917504) (-720896) (131072) (65536) t_172 = true := by decide +kernel
private def t_173 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,36⟩ 6) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,37⟩ 4) .skip)) .skip) (.splitX3 (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨22,19⟩ 4) (.leaf ⟨116,-4⟩ ⟨0,0⟩ ⟨34,33⟩ 3))) .skip)
private theorem c_173 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (851968) (-589824) (65536) (65536) t_173 = true := by decide +kernel
private def t_174 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨70,-2⟩ ⟨0,0⟩ ⟨24,27⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,21⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_174 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (851968) (-589824) (65536) (65536) t_174 = true := by decide +kernel
private def t_175 : TwoVarTree := .splitY2 t_173 t_174
private theorem c_175 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (851968) (-589824) (65536) (65536) t_175 = true := combine_splitY2 (by decide) c_173 c_174
private def t_176 : TwoVarTree := .skip
private theorem c_176 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (983040) (-589824) (65536) (65536) t_176 = true := by decide +kernel
private def t_177 : TwoVarTree := .splitX3 t_175 t_176
private theorem c_177 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (917504) (-589824) (131072) (65536) t_177 = true := combine_splitX3 (by decide) c_175 c_176
private def t_178 : TwoVarTree := .splitY3 t_172 t_177
private theorem c_178 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (917504) (-655360) (131072) (131072) t_178 = true := combine_splitY3 (by decide) c_172 c_177
private def t_179 : TwoVarTree := .splitX2 t_171 t_178
private theorem c_179 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (917504) (-655360) (131072) (131072) t_179 = true := combine_splitX2 (by decide) c_171 c_178
private def t_180 : TwoVarTree := .splitX3 t_140 t_179
private theorem c_180 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (786432) (-655360) (262144) (131072) t_180 = true := combine_splitX3 (by decide) c_140 c_179

def s2_tree_71 : TwoVarTree := t_180
theorem s2_cert_71 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (786432) (-655360) (262144) (131072) s2_tree_71 = true := c_180

end DualSmale
