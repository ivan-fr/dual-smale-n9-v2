import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨118,-20⟩ ⟨0,0⟩ ⟨19,67⟩ 3)) .skip) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨104,8⟩ ⟨-1,-1⟩ 2)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨102,22⟩ ⟨-1,-1⟩ 2))) (.splitY3 .skip (.leaf ⟨134,0⟩ ⟨0,0⟩ ⟨18,67⟩ 2))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨94,26⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨120,32⟩ ⟨-1,-1⟩ 5)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨126,26⟩ ⟨-1,-1⟩ 3))))) .skip)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨104,-14⟩ ⟨0,0⟩ ⟨21,62⟩ 4)) .skip)))) .skip)) .skip)
private theorem c_0 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (589824) (-884736) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨96,-8⟩ ⟨0,0⟩ ⟨13,43⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_1 : checkTwoVarTree false (-720896) (557056) (65536) (32768) (557056) (-819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨12,43⟩ 3)
private theorem c_2 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (540672) (-835584) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 .skip (.leaf ⟨120,8⟩ ⟨0,0⟩ ⟨14,57⟩ 2)) .skip)
private theorem c_3 : checkTwoVarTree false (-753664) (606208) (32768) (16384) (573440) (-835584) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,65⟩ 3) (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨7,21⟩ 2)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,12⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨64,-8⟩ ⟨0,0⟩ ⟨11,33⟩ 2) (.leaf ⟨0,0⟩ ⟨120,26⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨68,0⟩ ⟨0,0⟩ ⟨11,33⟩ 3) (.leaf ⟨0,0⟩ ⟨126,22⟩ ⟨-1,-1⟩ 3))))) (.splitY3 .skip (.leaf ⟨48,-2⟩ ⟨0,0⟩ ⟨7,21⟩ 2)))
private theorem c_4 : checkTwoVarTree false (-753664) (638976) (32768) (16384) (573440) (-835584) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (573440) (-835584) (16384) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (557056) (-835584) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,25⟩ 2)
private theorem c_7 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (557056) (-802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (557056) (-819200) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨39,10⟩ ⟨0,0⟩ ⟨0,16⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,25⟩ 2))
private theorem c_9 : checkTwoVarTree false (-688128) (622592) (32768) (32768) (557056) (-819200) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-720896) (622592) (65536) (32768) (557056) (-819200) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_1 t_10
private theorem c_11 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (557056) (-819200) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨47,16⟩ ⟨0,0⟩ ⟨0,24⟩ 7) .skip)) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,65⟩ 4) .skip)) .skip) (.splitX3 (.leaf ⟨51,16⟩ ⟨0,0⟩ ⟨0,24⟩ 4) (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,33⟩ 6) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,66⟩ 4) .skip)))) .skip))
private theorem c_12 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (622592) (-819200) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (589824) (-819200) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_0 t_13
private theorem c_14 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (589824) (-851968) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_0 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree false (-589824) (589824) (65536) (65536) (589824) (-851968) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (589824) (-851968) (65536) (65536) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,20⟩ ⟨-1,-1⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,24⟩ ⟨-1,-1⟩ 2) (.splitY2 (.splitY3 (.leaf ⟨110,-4⟩ ⟨0,0⟩ ⟨17,63⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,16⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 7))) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,30⟩ ⟨-1,-1⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,61⟩ 4))))
private theorem c_17 : checkTwoVarTree false (-770048) (663552) (16384) (8192) (557056) (-884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨102,-8⟩ ⟨-1,0⟩ 2) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,44⟩ ⟨-1,-1⟩ 3))) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨102,26⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,61⟩ 5)))
private theorem c_18 : checkTwoVarTree false (-770048) (679936) (16384) (8192) (557056) (-884736) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-770048) (671744) (16384) (16384) (557056) (-884736) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨17,64⟩ 5) (.leaf ⟨68,-10⟩ ⟨0,0⟩ ⟨9,34⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,31⟩ 6)))
private theorem c_20 : checkTwoVarTree false (-737280) (671744) (16384) (16384) (557056) (-884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (557056) (-884736) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-4⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨31,-148⟩ ⟨0,0⟩ ⟨128,-4⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,-36⟩ ⟨-1,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,31⟩ 4)))
private theorem c_22 : checkTwoVarTree false (-770048) (696320) (16384) (8192) (557056) (-884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,-44⟩ ⟨-1,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,90⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨120,-36⟩ ⟨-1,0⟩ 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,31⟩ 4)))
private theorem c_23 : checkTwoVarTree false (-770048) (712704) (16384) (8192) (557056) (-884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-770048) (704512) (16384) (16384) (557056) (-884736) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨-1,-1⟩ 4)) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,2⟩ ⟨-1,-1⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨120,-2⟩ ⟨0,0⟩ ⟨11,57⟩ 2)) (.splitY3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨17,64⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 4)))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,31⟩ 4)))
private theorem c_25 : checkTwoVarTree false (-737280) (696320) (16384) (8192) (557056) (-884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨104,0⟩ ⟨-1,-1⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨118,10⟩ ⟨-1,-1⟩ 6))) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-2⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨124,-2⟩ ⟨0,0⟩ ⟨17,64⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,4⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨124,10⟩ ⟨-1,-1⟩ 5))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,31⟩ 4)))
private theorem c_26 : checkTwoVarTree false (-737280) (712704) (16384) (8192) (557056) (-884736) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-737280) (704512) (16384) (16384) (557056) (-884736) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_24 t_27
private theorem c_28 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (557056) (-884736) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitY2 t_21 t_28
private theorem c_29 : checkTwoVarTree false (-753664) (688128) (32768) (32768) (557056) (-884736) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_21 c_28
private def t_30 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨126,-2⟩ ⟨0,0⟩ ⟨17,64⟩ 4) (.leaf ⟨94,-2⟩ ⟨0,0⟩ ⟨11,41⟩ 2)) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,31⟩ 6) .skip))))
private theorem c_30 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (557056) (-884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (557056) (-884736) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-48⟩ ⟨-1,0⟩ 3))) .skip)
private theorem c_32 : checkTwoVarTree false (-770048) (737280) (16384) (16384) (557056) (-884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨108,14⟩ ⟨-1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨124,20⟩ ⟨-1,-1⟩ 5)) (.leaf ⟨120,-8⟩ ⟨0,0⟩ ⟨27,91⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨96,22⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,31⟩ 5)))
private theorem c_33 : checkTwoVarTree false (-737280) (729088) (16384) (8192) (557056) (-884736) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-28⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨92,-20⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,99⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-32⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨96,-24⟩ ⟨-1,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,31⟩ 6)))
private theorem c_34 : checkTwoVarTree false (-737280) (745472) (16384) (8192) (557056) (-884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-737280) (737280) (16384) (16384) (557056) (-884736) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (557056) (-884736) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨108,-24⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,92⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,-28⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,63⟩ 7))) .skip))
private theorem c_37 : checkTwoVarTree false (-753664) (770048) (32768) (16384) (557056) (-884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-753664) (753664) (32768) (32768) (557056) (-884736) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨106,-4⟩ ⟨0,0⟩ ⟨16,63⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨120,20⟩ ⟨-1,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨124,24⟩ ⟨-1,-1⟩ 3)) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨110,-4⟩ ⟨0,0⟩ ⟨16,63⟩ 3))))) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,62⟩ 4)) (.splitY2 .skip (.splitX2 (.leaf ⟨132,-10⟩ ⟨0,0⟩ ⟨27,92⟩ 5) .skip)))
private theorem c_39 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (557056) (-901120) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨124,-8⟩ ⟨0,0⟩ ⟨17,64⟩ 3) (.leaf ⟨0,0⟩ ⟨124,18⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨122,-16⟩ ⟨0,0⟩ ⟨17,65⟩ 3) (.leaf ⟨0,0⟩ ⟨86,-28⟩ ⟨-1,0⟩ 3))) (.splitY3 (.leaf ⟨126,-12⟩ ⟨0,0⟩ ⟨17,65⟩ 3) (.leaf ⟨90,-16⟩ ⟨0,0⟩ ⟨11,41⟩ 2)))
private theorem c_40 : checkTwoVarTree false (-704512) (729088) (16384) (8192) (540672) (-868352) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨126,16⟩ ⟨-1,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨90,36⟩ ⟨-1,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨134,-2⟩ ⟨0,0⟩ ⟨17,65⟩ 3) (.leaf ⟨0,0⟩ ⟨124,20⟩ ⟨-1,-1⟩ 6)) (.splitY3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨17,65⟩ 3) (.leaf ⟨-1,2⟩ ⟨126,-4⟩ ⟨-1,-1⟩ 3))))
private theorem c_41 : checkTwoVarTree false (-704512) (745472) (16384) (8192) (540672) (-868352) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-704512) (737280) (16384) (16384) (540672) (-868352) (16384) (16384) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨132,-10⟩ ⟨0,0⟩ ⟨17,65⟩ 4) (.leaf ⟨23,5⟩ ⟨0,0⟩ ⟨0,10⟩ 2))
private theorem c_43 : checkTwoVarTree false (-671744) (737280) (16384) (16384) (540672) (-868352) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (540672) (-868352) (16384) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨56,-2⟩ ⟨0,0⟩ ⟨10,31⟩ 3) (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨21,63⟩ 4)) (.splitY3 .skip (.leaf ⟨134,-2⟩ ⟨0,0⟩ ⟨21,64⟩ 4)))
private theorem c_45 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (573440) (-868352) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (557056) (-868352) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-20⟩ ⟨-1,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨132,-10⟩ ⟨0,0⟩ ⟨17,65⟩ 3) (.leaf ⟨0,1⟩ ⟨104,20⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨104,-6⟩ ⟨-1,-1⟩ 3)))
private theorem c_47 : checkTwoVarTree false (-704512) (761856) (16384) (8192) (540672) (-868352) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨126,22⟩ ⟨-1,-1⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨19,62⟩ 2) (.leaf ⟨67,0⟩ ⟨0,0⟩ ⟨10,32⟩ 3)) (.splitY3 (.leaf ⟨112,-10⟩ ⟨0,0⟩ ⟨19,62⟩ 2) (.leaf ⟨34,0⟩ ⟨0,0⟩ ⟨5,16⟩ 3))))
private theorem c_48 : checkTwoVarTree false (-704512) (761856) (16384) (8192) (573440) (-868352) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-704512) (761856) (16384) (8192) (557056) (-868352) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-40⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨110,-20⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,18⟩ ⟨-1,-1⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨122,-20⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨126,-16⟩ ⟨-1,-1⟩ 3))))
private theorem c_50 : checkTwoVarTree false (-704512) (778240) (16384) (8192) (557056) (-868352) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-704512) (770048) (16384) (16384) (557056) (-868352) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,20⟩ 5) (.splitY3 (.leaf ⟨120,-2⟩ ⟨0,0⟩ ⟨19,63⟩ 3) (.leaf ⟨140,0⟩ ⟨0,0⟩ ⟨21,64⟩ 4)))
private theorem c_52 : checkTwoVarTree false (-671744) (770048) (16384) (16384) (557056) (-868352) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (557056) (-868352) (32768) (16384) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY2 t_46 t_53
private theorem c_54 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (557056) (-868352) (32768) (16384) t_54 = true := combine_splitY2 (by decide) c_46 c_53
private def t_55 : TwoVarTree := .splitY3 t_39 t_54
private theorem c_55 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (557056) (-884736) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_39 c_54
private def t_56 : TwoVarTree := .splitX2 t_38 t_55
private theorem c_56 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (557056) (-884736) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_38 c_55
private def t_57 : TwoVarTree := .splitY2 t_31 t_56
private theorem c_57 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (557056) (-884736) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_31 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨128,6⟩ ⟨0,0⟩ ⟨15,95⟩ 5) .skip) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,36⟩ ⟨0,0⟩ ⟨-3,96⟩ 4) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨106,-8⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨110,-2⟩ ⟨-1,-1⟩ 2)) .skip)) (.splitX3 (.leaf ⟨43,-155⟩ ⟨0,0⟩ ⟨112,4⟩ 4) .skip)))) .skip)
private theorem c_58 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (622592) (-884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨100,-48⟩ ⟨-1,0⟩ 4) .skip)) .skip) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨144,-18⟩ ⟨0,0⟩ ⟨35,92⟩ 4) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨72,-10⟩ ⟨0,0⟩ ⟨17,46⟩ 4) .skip)))) (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,1⟩ ⟨108,8⟩ ⟨-1,-1⟩ 4) .skip)) .skip))) (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,61⟩ 3) .skip)))
private theorem c_59 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (622592) (-884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (622592) (-884736) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_57 t_60
private theorem c_61 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (589824) (-884736) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨12,43⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,16⟩ ⟨-1,-1⟩ 2) (.splitY2 (.leaf ⟨140,-12⟩ ⟨0,0⟩ ⟨23,66⟩ 6) (.leaf ⟨0,0⟩ ⟨126,28⟩ ⟨-1,-1⟩ 4)))) (.leaf ⟨84,0⟩ ⟨0,0⟩ ⟨8,25⟩ 5))
private theorem c_62 : checkTwoVarTree false (-770048) (663552) (16384) (8192) (557056) (-819200) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-12⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨106,26⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))
private theorem c_63 : checkTwoVarTree false (-770048) (679936) (16384) (8192) (557056) (-819200) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (-770048) (671744) (16384) (16384) (557056) (-819200) (32768) (32768) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨58,-1⟩ ⟨0,0⟩ ⟨6,22⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,20⟩ 3)) (.leaf ⟨86,0⟩ ⟨0,0⟩ ⟨8,25⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨30,0⟩ ⟨0,0⟩ ⟨3,11⟩ 3) (.leaf ⟨46,-2⟩ ⟨0,0⟩ ⟨7,20⟩ 8)) (.leaf ⟨88,0⟩ ⟨0,0⟩ ⟨8,25⟩ 4)))
private theorem c_65 : checkTwoVarTree false (-737280) (671744) (16384) (16384) (557056) (-819200) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX2 t_64 t_65
private theorem c_66 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (557056) (-819200) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨100,-40⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)))
private theorem c_67 : checkTwoVarTree false (-770048) (704512) (16384) (16384) (557056) (-819200) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨61,0⟩ ⟨0,0⟩ ⟨6,22⟩ 3) (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨7,20⟩ 7)) (.leaf ⟨90,0⟩ ⟨0,0⟩ ⟨8,25⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨62,-1⟩ ⟨0,0⟩ ⟨6,22⟩ 3) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨13,40⟩ 5)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,13⟩ 2)))
private theorem c_68 : checkTwoVarTree false (-737280) (704512) (16384) (16384) (557056) (-819200) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (557056) (-819200) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_66 t_69
private theorem c_70 : checkTwoVarTree false (-753664) (688128) (32768) (32768) (557056) (-819200) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨63,0⟩ ⟨0,0⟩ ⟨6,22⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,20⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,13⟩ 2))
private theorem c_71 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (557056) (-819200) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (557056) (-819200) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨92,-10⟩ ⟨0,0⟩ ⟨13,40⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,41⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4))
private theorem c_73 : checkTwoVarTree false (-753664) (753664) (32768) (32768) (557056) (-819200) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨34,0⟩ ⟨0,0⟩ ⟨3,11⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,41⟩ 3)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨108,-30⟩ ⟨-1,0⟩ 8) (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨13,41⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,41⟩ 3))) (.splitX3 (.leaf ⟨80,-6⟩ ⟨0,0⟩ ⟨7,25⟩ 2) (.leaf ⟨104,-14⟩ ⟨0,0⟩ ⟨14,41⟩ 4))))
private theorem c_74 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (557056) (-835584) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.leaf ⟨54,0⟩ ⟨0,0⟩ ⟨4,13⟩ 3)
private theorem c_75 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (557056) (-802816) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (557056) (-819200) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (557056) (-819200) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitY2 t_72 t_77
private theorem c_78 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (557056) (-819200) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_72 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,33⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,24⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨102,26⟩ ⟨0,0⟩ ⟨2,65⟩ 3) (.leaf ⟨68,-2⟩ ⟨0,0⟩ ⟨13,32⟩ 3)) (.splitY3 (.leaf ⟨108,-12⟩ ⟨0,0⟩ ⟨25,61⟩ 3) (.leaf ⟨0,0⟩ ⟨120,36⟩ ⟨-1,-1⟩ 4))))) (.splitY3 .skip (.leaf ⟨70,-2⟩ ⟨0,0⟩ ⟨13,32⟩ 3))) (.splitX2 (.leaf ⟨136,14⟩ ⟨0,0⟩ ⟨9,97⟩ 6) .skip))
private theorem c_79 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (622592) (-835584) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.leaf ⟨108,-4⟩ ⟨0,0⟩ ⟨17,41⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,66⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,67⟩ 6)) (.splitY3 (.leaf ⟨60,6⟩ ⟨0,0⟩ ⟨4,33⟩ 3) (.leaf ⟨8,3⟩ ⟨0,0⟩ ⟨0,4⟩ 2))))
private theorem c_80 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (622592) (-802816) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (622592) (-819200) (32768) (32768) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨94,34⟩ ⟨-1,-1⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨124,28⟩ ⟨-1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨132,10⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨144,26⟩ ⟨0,0⟩ ⟨8,97⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,41⟩ 2) (.splitX2 (.leaf ⟨-1,2⟩ ⟨124,0⟩ ⟨-1,-1⟩ 3) (.leaf ⟨132,24⟩ ⟨0,0⟩ ⟨8,67⟩ 6))))
private theorem c_82 : checkTwoVarTree false (-770048) (696320) (16384) (8192) (622592) (-819200) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-38⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,2⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-30⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨124,-6⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨94,-42⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨124,-20⟩ ⟨-1,-1⟩ 3))))
private theorem c_83 : checkTwoVarTree false (-770048) (712704) (16384) (8192) (622592) (-819200) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree false (-770048) (704512) (16384) (16384) (622592) (-819200) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨25,78⟩ 3) (.leaf ⟨68,-8⟩ ⟨0,0⟩ ⟨13,32⟩ 3)) (.leaf ⟨152,26⟩ ⟨0,0⟩ ⟨9,98⟩ 4)) (.splitX3 (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨17,41⟩ 3) (.splitY3 (.leaf ⟨128,22⟩ ⟨0,0⟩ ⟨8,67⟩ 3) (.leaf ⟨96,-8⟩ ⟨0,0⟩ ⟨19,39⟩ 2))))
private theorem c_85 : checkTwoVarTree false (-737280) (704512) (16384) (16384) (622592) (-819200) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (622592) (-819200) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_81 t_86
private theorem c_87 : checkTwoVarTree false (-753664) (688128) (32768) (32768) (622592) (-819200) (32768) (32768) t_87 = true := combine_splitY2 (by decide) c_81 c_86
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨142,32⟩ ⟨0,0⟩ ⟨6,69⟩ 3)) .skip)) .skip) (.splitX3 (.leaf ⟨39,11⟩ ⟨0,0⟩ ⟨0,16⟩ 3) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨132,20⟩ ⟨0,0⟩ ⟨9,67⟩ 3) (.leaf ⟨17,7⟩ ⟨0,0⟩ ⟨0,8⟩ 2)) .skip))))
private theorem c_88 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (622592) (-819200) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (622592) (-819200) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨100,-48⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨104,0⟩ ⟨-1,-1⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨106,-10⟩ ⟨-1,-1⟩ 4))) .skip)
private theorem c_90 : checkTwoVarTree false (-770048) (737280) (16384) (16384) (622592) (-819200) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,2⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨58,-6⟩ ⟨0,0⟩ ⟨12,31⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨-1,-1⟩ 8))) (.leaf ⟨134,24⟩ ⟨0,0⟩ ⟨9,83⟩ 4)) (.splitX3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨17,41⟩ 3) (.splitX2 (.leaf ⟨136,56⟩ ⟨0,0⟩ ⟨-1,69⟩ 7) (.leaf ⟨136,56⟩ ⟨0,0⟩ ⟨-5,69⟩ 5))))
private theorem c_91 : checkTwoVarTree false (-737280) (729088) (16384) (8192) (622592) (-819200) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-2⟩ ⟨-1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨-1,-1⟩ 5)) (.leaf ⟨104,16⟩ ⟨0,0⟩ ⟨5,65⟩ 4)) (.splitX3 (.leaf ⟨0,1⟩ ⟨108,4⟩ ⟨-1,-1⟩ 3) (.leaf ⟨144,8⟩ ⟨0,0⟩ ⟨10,69⟩ 6)))
private theorem c_92 : checkTwoVarTree false (-737280) (745472) (16384) (8192) (622592) (-819200) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree false (-737280) (737280) (16384) (16384) (622592) (-819200) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX2 t_90 t_93
private theorem c_94 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (622592) (-819200) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-1,-1⟩ 5) (.leaf ⟨104,10⟩ ⟨0,0⟩ ⟨5,65⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨102,-42⟩ ⟨-1,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨9,19⟩ 2))) .skip))
private theorem c_95 : checkTwoVarTree false (-753664) (770048) (32768) (16384) (622592) (-819200) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree false (-753664) (753664) (32768) (32768) (622592) (-819200) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨120,-16⟩ ⟨0,0⟩ ⟨25,62⟩ 3) (.leaf ⟨126,8⟩ ⟨0,0⟩ ⟨15,55⟩ 3)) (.splitY3 .skip (.leaf ⟨90,-14⟩ ⟨0,0⟩ ⟨16,39⟩ 3)))
private theorem c_97 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (606208) (-835584) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨138,-12⟩ ⟨0,0⟩ ⟨25,63⟩ 8) (.leaf ⟨0,0⟩ ⟨122,18⟩ ⟨-1,-1⟩ 4)) (.splitY2 (.leaf ⟨140,-12⟩ ⟨0,0⟩ ⟨25,63⟩ 7) (.leaf ⟨140,32⟩ ⟨0,0⟩ ⟨6,67⟩ 6))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,4⟩ ⟨-1,-1⟩ 3) (.leaf ⟨140,28⟩ ⟨0,0⟩ ⟨6,67⟩ 7))) (.splitY3 (.leaf ⟨46,-2⟩ ⟨0,0⟩ ⟨8,21⟩ 3) (.leaf ⟨96,-8⟩ ⟨0,0⟩ ⟨15,39⟩ 3)))
private theorem c_98 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (606208) (-835584) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (606208) (-835584) (16384) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.leaf ⟨112,20⟩ ⟨0,0⟩ ⟨6,65⟩ 8)
private theorem c_100 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (638976) (-835584) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (622592) (-835584) (32768) (16384) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX3 (.leaf ⟨128,-6⟩ ⟨0,0⟩ ⟨17,42⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨9,19⟩ 4))
private theorem c_102 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (622592) (-802816) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (622592) (-819200) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX2 t_96 t_103
private theorem c_104 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (622592) (-819200) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_96 c_103
private def t_105 : TwoVarTree := .splitY2 t_89 t_104
private theorem c_105 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (622592) (-819200) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_89 c_104
private def t_106 : TwoVarTree := .splitX3 t_78 t_105
private theorem c_106 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (589824) (-819200) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_78 c_105
private def t_107 : TwoVarTree := .splitY3 t_61 t_106
private theorem c_107 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (589824) (-851968) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_61 c_106
private def t_108 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,40⟩ 5)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨21,64⟩ 4)) .skip)))) .skip)) .skip)
private theorem c_108 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (589824) (-884736) (65536) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨45,9⟩ ⟨0,0⟩ ⟨0,16⟩ 3) .skip) (.leaf ⟨29,8⟩ ⟨0,0⟩ ⟨0,8⟩ 5)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨25,6⟩ ⟨0,0⟩ ⟨0,8⟩ 3) (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨14,41⟩ 8)) (.leaf ⟨58,0⟩ ⟨0,0⟩ ⟨4,13⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨53,12⟩ ⟨0,0⟩ ⟨0,16⟩ 3) .skip) (.leaf ⟨35,10⟩ ⟨0,0⟩ ⟨0,8⟩ 3))))
private theorem c_109 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (557056) (-819200) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,39⟩ 4)) .skip) (.splitX3 (.leaf ⟨136,-6⟩ ⟨0,0⟩ ⟨17,42⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨9,19⟩ 3))) (.splitY3 .skip (.splitX3 (.leaf ⟨12,5⟩ ⟨0,0⟩ ⟨0,4⟩ 3) .skip))))
private theorem c_110 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (622592) (-819200) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX3 t_109 t_110
private theorem c_111 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (589824) (-819200) (65536) (32768) t_111 = true := combine_splitX3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY3 t_108 t_111
private theorem c_112 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (589824) (-851968) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_108 c_111
private def t_113 : TwoVarTree := .splitX2 t_107 t_112
private theorem c_113 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (589824) (-851968) (65536) (65536) t_113 = true := combine_splitX2 (by decide) c_107 c_112
private def t_114 : TwoVarTree := .splitY2 t_16 t_113
private theorem c_114 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (589824) (-851968) (65536) (65536) t_114 = true := combine_splitY2 (by decide) c_16 c_113
private def t_115 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨92,-155⟩ ⟨0,0⟩ ⟨112,32⟩ 5)) .skip)) .skip)) .skip)) .skip)
private theorem c_115 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (720896) (-851968) (65536) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨54,5⟩ ⟨0,0⟩ ⟨6,32⟩ 5) (.leaf ⟨64,12⟩ ⟨0,0⟩ ⟨4,47⟩ 3))) .skip) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,65⟩ 2) (.leaf ⟨136,16⟩ ⟨0,0⟩ ⟨19,94⟩ 2))) .skip) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,63⟩ 4))) (.splitX2 .skip (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,64⟩ 5)) .skip))) (.splitY3 .skip (.splitX3 (.leaf ⟨65,-171⟩ ⟨0,0⟩ ⟨96,0⟩ 5) (.leaf ⟨102,10⟩ ⟨0,0⟩ ⟨16,63⟩ 3))))) .skip))
private theorem c_116 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (720896) (-851968) (65536) (65536) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨60,-151⟩ ⟨0,0⟩ ⟨80,0⟩ 4) .skip)) .skip)) .skip))
private theorem c_117 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (720896) (-851968) (65536) (65536) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX2 t_116 t_117
private theorem c_118 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (720896) (-851968) (65536) (65536) t_118 = true := combine_splitX2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitY2 t_115 t_118
private theorem c_119 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (720896) (-851968) (65536) (65536) t_119 = true := combine_splitY2 (by decide) c_115 c_118
private def t_120 : TwoVarTree := .splitX3 t_114 t_119
private theorem c_120 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (655360) (-851968) (131072) (65536) t_120 = true := combine_splitX3 (by decide) c_114 c_119

def s2_tree_70 : TwoVarTree := t_120
theorem s2_cert_70 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (655360) (-851968) (131072) (65536) s2_tree_70 = true := c_120

end DualSmale
