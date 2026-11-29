import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨59,43⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨45,35⟩ ⟨104,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨81,51⟩ ⟨128,0⟩ ⟨0,0⟩ 1))
private theorem c_0 : checkTwoVarTree true (851968) (557056) (65536) (32768) (65536) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨143,102⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨48,0⟩ ⟨71,-50⟩ ⟨0,0⟩ 1) (.leaf ⟨50,37⟩ ⟨120,4⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨121,89⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨45,35⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨81,51⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_1 : checkTwoVarTree true (851968) (557056) (65536) (32768) (196608) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (851968) (557056) (65536) (32768) (131072) (851968) (131072) (65536) t_2 = true := combine_splitX3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨6,4⟩ ⟨43,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,5⟩ ⟨43,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,2⟩ ⟨17,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨6,5⟩ ⟨40,0⟩ ⟨0,0⟩ 5) (.leaf ⟨6,5⟩ ⟨40,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨6,4⟩ ⟨33,0⟩ ⟨0,0⟩ 2)))
private theorem c_3 : checkTwoVarTree true (819200) (540672) (32768) (16384) (65536) (950272) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨128,36⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨42,-4⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨3,2⟩ ⟨36,-3⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨6,4⟩ ⟨64,-7⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨188,12⟩ ⟨0,0⟩ 2))))))
private theorem c_4 : checkTwoVarTree true (819200) (540672) (32768) (16384) (32768) (1015808) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨38,-4⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨36,-4⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,2⟩ ⟨36,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨3,2⟩ ⟨32,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨31,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.leaf ⟨3,2⟩ ⟨34,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨7,13⟩ ⟨196,52⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_5 : checkTwoVarTree true (819200) (540672) (32768) (16384) (98304) (1015808) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (819200) (540672) (32768) (16384) (65536) (1015808) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (819200) (540672) (32768) (16384) (65536) (983040) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨43,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨18,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨3,2⟩ ⟨19,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨17,0⟩ ⟨0,0⟩ 2)))
private theorem c_8 : checkTwoVarTree true (819200) (573440) (32768) (16384) (65536) (950272) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨6,9⟩ ⟨122,32⟩ ⟨0,0⟩ 5) (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_9 : checkTwoVarTree true (802816) (573440) (16384) (16384) (32768) (1015808) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,2⟩ ⟨35,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨184,16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,11⟩ ⟨192,48⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨3,2⟩ ⟨34,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨176,8⟩ ⟨0,0⟩ 4) (.leaf ⟨6,5⟩ ⟨152,8⟩ ⟨0,0⟩ 4))))
private theorem c_10 : checkTwoVarTree true (835584) (573440) (16384) (16384) (32768) (1015808) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (819200) (573440) (32768) (16384) (32768) (1015808) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,13⟩ ⟨136,56⟩ ⟨0,0⟩ 2) (.leaf ⟨6,4⟩ ⟨70,-7⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨33,-4⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨6,4⟩ ⟨70,-7⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨33,-4⟩ ⟨0,0⟩ 5)) .skip))
private theorem c_12 : checkTwoVarTree true (802816) (573440) (16384) (16384) (98304) (1015808) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨176,48⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,11⟩ ⟨168,64⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨160,24⟩ ⟨0,0⟩ 5) (.leaf ⟨2,3⟩ ⟨48,16⟩ ⟨0,0⟩ 6))))
private theorem c_13 : checkTwoVarTree true (835584) (573440) (16384) (16384) (98304) (1015808) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (819200) (573440) (32768) (16384) (98304) (1015808) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (819200) (573440) (32768) (16384) (65536) (1015808) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitY3 t_8 t_15
private theorem c_16 : checkTwoVarTree true (819200) (573440) (32768) (16384) (65536) (983040) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_8 c_15
private def t_17 : TwoVarTree := .splitY2 t_7 t_16
private theorem c_17 : checkTwoVarTree true (819200) (557056) (32768) (32768) (65536) (983040) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_7 c_16
private def t_18 : TwoVarTree := (.leaf ⟨27,16⟩ ⟨128,0⟩ ⟨0,0⟩ 6)
private theorem c_18 : checkTwoVarTree true (884736) (540672) (32768) (16384) (65536) (950272) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,8⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨7,5⟩ ⟨184,16⟩ ⟨0,0⟩ 5) (.leaf ⟨7,5⟩ ⟨184,24⟩ ⟨0,0⟩ 4))) (.leaf ⟨7,9⟩ ⟨160,48⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,8⟩ ⟨144,0⟩ ⟨0,0⟩ 2))
private theorem c_19 : checkTwoVarTree true (884736) (540672) (32768) (16384) (32768) (1015808) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,8⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨7,5⟩ ⟨168,24⟩ ⟨0,0⟩ 4) (.leaf ⟨7,5⟩ ⟨152,20⟩ ⟨0,0⟩ 4))) (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_20 : checkTwoVarTree true (884736) (540672) (32768) (16384) (98304) (1015808) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (884736) (540672) (32768) (16384) (65536) (1015808) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_18 t_21
private theorem c_22 : checkTwoVarTree true (884736) (540672) (32768) (16384) (65536) (983040) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨152,24⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨13,8⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨144,-12⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))))
private theorem c_23 : checkTwoVarTree true (884736) (573440) (32768) (16384) (65536) (983040) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (884736) (557056) (32768) (32768) (65536) (983040) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_17 t_24
private theorem c_25 : checkTwoVarTree true (851968) (557056) (65536) (32768) (65536) (983040) (65536) (65536) t_25 = true := combine_splitX2 (by decide) c_17 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,16⟩ ⟨98,-8⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨6,4⟩ ⟨43,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨6,5⟩ ⟨45,1⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨20,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨25,17⟩ ⟨106,-4⟩ ⟨0,0⟩ 1) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨13,9⟩ ⟨70,0⟩ ⟨0,0⟩ 4))
private theorem c_26 : checkTwoVarTree true (819200) (540672) (32768) (16384) (163840) (950272) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨25,20⟩ ⟨112,4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨6,4⟩ ⟨41,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨21,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨25,17⟩ ⟨110,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨6,5⟩ ⟨45,1⟩ ⟨0,0⟩ 2) (.leaf ⟨6,4⟩ ⟨41,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨21,0⟩ ⟨0,0⟩ 2)))))
private theorem c_27 : checkTwoVarTree true (802816) (540672) (16384) (16384) (229376) (950272) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨48,1⟩ ⟨0,0⟩ 1) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 3))
private theorem c_28 : checkTwoVarTree true (835584) (540672) (16384) (16384) (229376) (950272) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (819200) (540672) (32768) (16384) (229376) (950272) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (819200) (540672) (32768) (16384) (196608) (950272) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,4⟩ ⟨72,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨31,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨30,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨3,2⟩ ⟨31,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨3,2⟩ ⟨33,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨29,0⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_31 : checkTwoVarTree true (819200) (540672) (32768) (16384) (163840) (1015808) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨30,0⟩ ⟨0,0⟩ 3)) .skip) .skip) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,2⟩ ⟨29,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨28,0⟩ ⟨0,0⟩ 4))) .skip)))
private theorem c_32 : checkTwoVarTree true (819200) (540672) (32768) (16384) (229376) (1015808) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (819200) (540672) (32768) (16384) (196608) (1015808) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (819200) (540672) (32768) (16384) (196608) (983040) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨3,2⟩ ⟨18,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨6,5⟩ ⟨41,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,2⟩ ⟨17,0⟩ ⟨0,0⟩ 2))
private theorem c_35 : checkTwoVarTree true (819200) (573440) (32768) (16384) (163840) (950272) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,21⟩ ⟨120,4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨43,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨6,5⟩ ⟨45,1⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨41,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨25,18⟩ ⟨120,0⟩ ⟨0,0⟩ 1) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 6))) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 4))
private theorem c_36 : checkTwoVarTree true (819200) (573440) (32768) (16384) (229376) (950272) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (819200) (573440) (32768) (16384) (196608) (950272) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨35,-1⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨6,5⟩ ⟨72,1⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨33,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨68,1⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨6,5⟩ ⟨68,1⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_38 : checkTwoVarTree true (802816) (573440) (16384) (16384) (163840) (1015808) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨3,2⟩ ⟨30,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,2⟩ ⟨30,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨144,48⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨3,2⟩ ⟨30,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨6,5⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.leaf ⟨3,2⟩ ⟨36,-2⟩ ⟨0,0⟩ 2)))))
private theorem c_39 : checkTwoVarTree true (835584) (573440) (16384) (16384) (163840) (1015808) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (819200) (573440) (32768) (16384) (163840) (1015808) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,5⟩ ⟨68,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,3⟩ ⟨44,0⟩ ⟨0,0⟩ 3)))) .skip))
private theorem c_41 : checkTwoVarTree true (802816) (573440) (16384) (16384) (229376) (1015808) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨31,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,2⟩ ⟨28,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 7) (.leaf ⟨3,2⟩ ⟨27,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨3,2⟩ ⟨28,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨14,8⟩ ⟨128,-8⟩ ⟨9,-11⟩ 2)) .skip)))
private theorem c_42 : checkTwoVarTree true (835584) (573440) (16384) (16384) (229376) (1015808) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (819200) (573440) (32768) (16384) (229376) (1015808) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (819200) (573440) (32768) (16384) (196608) (1015808) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY3 t_37 t_44
private theorem c_45 : checkTwoVarTree true (819200) (573440) (32768) (16384) (196608) (983040) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_37 c_44
private def t_46 : TwoVarTree := .splitY2 t_34 t_45
private theorem c_46 : checkTwoVarTree true (819200) (557056) (32768) (32768) (196608) (983040) (65536) (65536) t_46 = true := combine_splitY2 (by decide) c_34 c_45
private def t_47 : TwoVarTree := (.splitX3 (.leaf ⟨27,16⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨27,16⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_47 : checkTwoVarTree true (884736) (540672) (32768) (16384) (196608) (950272) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,8⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨144,-14⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨144,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,8⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨13,8⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨144,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_48 : checkTwoVarTree true (884736) (540672) (32768) (16384) (163840) (1015808) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨13,8⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨13,8⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨13,8⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,8⟩ ⟨132,0⟩ ⟨11,-11⟩ 4)))) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_49 : checkTwoVarTree true (884736) (540672) (32768) (16384) (229376) (1015808) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (884736) (540672) (32768) (16384) (196608) (1015808) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (884736) (540672) (32768) (16384) (196608) (983040) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨27,17⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))
private theorem c_52 : checkTwoVarTree true (884736) (573440) (32768) (16384) (196608) (950272) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨13,8⟩ ⟨144,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_53 : checkTwoVarTree true (884736) (573440) (32768) (16384) (196608) (1015808) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (884736) (573440) (32768) (16384) (196608) (983040) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (884736) (557056) (32768) (32768) (196608) (983040) (65536) (65536) t_55 = true := combine_splitY2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitX2 t_46 t_55
private theorem c_56 : checkTwoVarTree true (851968) (557056) (65536) (32768) (196608) (983040) (65536) (65536) t_56 = true := combine_splitX2 (by decide) c_46 c_55
private def t_57 : TwoVarTree := .splitX3 t_25 t_56
private theorem c_57 : checkTwoVarTree true (851968) (557056) (65536) (32768) (131072) (983040) (131072) (65536) t_57 = true := combine_splitX3 (by decide) c_25 c_56
private def t_58 : TwoVarTree := .splitY3 t_2 t_57
private theorem c_58 : checkTwoVarTree true (851968) (557056) (65536) (32768) (131072) (917504) (131072) (131072) t_58 = true := combine_splitY3 (by decide) c_2 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨45,34⟩ ⟨132,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,9⟩ ⟨200,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨83,64⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨25,18⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨25,19⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,9⟩ ⟨200,0⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree true (851968) (622592) (65536) (32768) (131072) (851968) (131072) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,3⟩ ⟨30,0⟩ ⟨0,0⟩ 1) (.leaf ⟨12,9⟩ ⟨76,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨4,3⟩ ⟨28,0⟩ ⟨0,0⟩ 2) (.leaf ⟨4,3⟩ ⟨24,0⟩ ⟨0,0⟩ 1)))
private theorem c_60 : checkTwoVarTree true (819200) (606208) (32768) (16384) (65536) (950272) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,9⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨184,12⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨6,9⟩ ⟨160,16⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨4,3⟩ ⟨48,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨3,7⟩ ⟨100,16⟩ ⟨0,0⟩ 2) (.leaf ⟨3,3⟩ ⟨104,20⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨112,48⟩ ⟨0,0⟩ 2)))))
private theorem c_61 : checkTwoVarTree true (802816) (606208) (16384) (16384) (32768) (1015808) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,7⟩ ⟨88,48⟩ ⟨0,0⟩ 3))
private theorem c_62 : checkTwoVarTree true (835584) (606208) (16384) (16384) (32768) (1015808) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (819200) (606208) (32768) (16384) (32768) (1015808) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,9⟩ ⟨148,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨6,5⟩ ⟨152,8⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.leaf ⟨4,3⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨80,16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨92,48⟩ ⟨0,0⟩ 2))))) (.splitY2 (.leaf ⟨3,7⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,9⟩ ⟨160,-4⟩ ⟨0,0⟩ 3)))
private theorem c_64 : checkTwoVarTree true (819200) (606208) (32768) (16384) (98304) (1015808) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (819200) (606208) (32768) (16384) (65536) (1015808) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_60 t_65
private theorem c_66 : checkTwoVarTree true (819200) (606208) (32768) (16384) (65536) (983040) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitX3 (.leaf ⟨4,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2) (.leaf ⟨4,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3))
private theorem c_67 : checkTwoVarTree true (819200) (638976) (32768) (16384) (65536) (950272) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,9⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨3,7⟩ ⟨120,56⟩ ⟨0,0⟩ 5)) (.leaf ⟨3,7⟩ ⟨96,42⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,7⟩ ⟨84,48⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,3⟩ ⟨80,12⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,7⟩ ⟨80,36⟩ ⟨0,0⟩ 4)) (.leaf ⟨12,9⟩ ⟨160,0⟩ ⟨0,0⟩ 3)))
private theorem c_68 : checkTwoVarTree true (819200) (638976) (32768) (16384) (65536) (1015808) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (819200) (638976) (32768) (16384) (65536) (983040) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (819200) (622592) (32768) (32768) (65536) (983040) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,6⟩ ⟨160,24⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip))) .skip)
private theorem c_71 : checkTwoVarTree true (884736) (622592) (32768) (32768) (65536) (983040) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (851968) (622592) (65536) (32768) (65536) (983040) (65536) (65536) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨12,9⟩ ⟨82,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨24,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨86,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,3⟩ ⟨24,0⟩ ⟨0,0⟩ 2)))
private theorem c_73 : checkTwoVarTree true (819200) (606208) (32768) (16384) (196608) (950272) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨12,9⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨12,9⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨12,9⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨4,3⟩ ⟨44,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨84,44⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨64,12⟩ ⟨0,0⟩ 2)))))
private theorem c_74 : checkTwoVarTree true (802816) (606208) (16384) (16384) (163840) (1015808) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨40,0⟩ ⟨0,0⟩ 2) (.leaf ⟨4,3⟩ ⟨48,-4⟩ ⟨0,0⟩ 7)) (.leaf ⟨4,3⟩ ⟨48,0⟩ ⟨0,0⟩ 4))
private theorem c_75 : checkTwoVarTree true (835584) (606208) (16384) (16384) (163840) (1015808) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (819200) (606208) (32768) (16384) (163840) (1015808) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,9⟩ ⟨140,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,9⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨124,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨12,9⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨124,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_77 : checkTwoVarTree true (802816) (606208) (16384) (16384) (229376) (1015808) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨40,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨10,-9⟩ 3) (.leaf ⟨13,9⟩ ⟨108,0⟩ ⟨11,-10⟩ 5))) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_78 : checkTwoVarTree true (835584) (606208) (16384) (16384) (229376) (1015808) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (819200) (606208) (32768) (16384) (229376) (1015808) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX3 t_76 t_79
private theorem c_80 : checkTwoVarTree true (819200) (606208) (32768) (16384) (196608) (1015808) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .splitY3 t_73 t_80
private theorem c_81 : checkTwoVarTree true (819200) (606208) (32768) (16384) (196608) (983040) (65536) (65536) t_81 = true := combine_splitY3 (by decide) c_73 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨12,9⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨12,9⟩ ⟨88,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))
private theorem c_82 : checkTwoVarTree true (819200) (638976) (32768) (16384) (196608) (950272) (65536) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,9⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨3,7⟩ ⟨82,40⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨144,-48⟩ ⟨5,-10⟩ 4))) (.leaf ⟨3,3⟩ ⟨64,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,3⟩ ⟨48,0⟩ ⟨0,0⟩ 4))
private theorem c_83 : checkTwoVarTree true (819200) (638976) (32768) (16384) (163840) (1015808) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨12,9⟩ ⟨124,0⟩ ⟨11,-8⟩ 8) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨11,10⟩ ⟨120,0⟩ ⟨11,-10⟩ 3)) .skip)) (.splitY3 (.leaf ⟨12,9⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨11,10⟩ ⟨124,8⟩ ⟨12,-9⟩ 4) (.leaf ⟨12,10⟩ ⟨120,0⟩ ⟨12,-9⟩ 3)))) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_84 : checkTwoVarTree true (819200) (638976) (32768) (16384) (229376) (1015808) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (819200) (638976) (32768) (16384) (196608) (1015808) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY3 t_82 t_85
private theorem c_86 : checkTwoVarTree true (819200) (638976) (32768) (16384) (196608) (983040) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitY2 t_81 t_86
private theorem c_87 : checkTwoVarTree true (819200) (622592) (32768) (32768) (196608) (983040) (65536) (65536) t_87 = true := combine_splitY2 (by decide) c_81 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))) .skip)
private theorem c_88 : checkTwoVarTree true (884736) (622592) (32768) (32768) (196608) (983040) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (851968) (622592) (65536) (32768) (196608) (983040) (65536) (65536) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX3 t_72 t_89
private theorem c_90 : checkTwoVarTree true (851968) (622592) (65536) (32768) (131072) (983040) (131072) (65536) t_90 = true := combine_splitX3 (by decide) c_72 c_89
private def t_91 : TwoVarTree := .splitY3 t_59 t_90
private theorem c_91 : checkTwoVarTree true (851968) (622592) (65536) (32768) (131072) (917504) (131072) (131072) t_91 = true := combine_splitY3 (by decide) c_59 c_90
private def t_92 : TwoVarTree := .splitY2 t_58 t_91
private theorem c_92 : checkTwoVarTree true (851968) (589824) (65536) (65536) (131072) (917504) (131072) (131072) t_92 = true := combine_splitY2 (by decide) c_58 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree true (983040) (589824) (65536) (65536) (131072) (917504) (131072) (131072) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (917504) (589824) (131072) (65536) (131072) (917504) (131072) (131072) t_94 = true := combine_splitX2 (by decide) c_92 c_93

def s3_tree_361 : TwoVarTree := t_94
theorem s3_cert_361 : checkTwoVarTree true (917504) (589824) (131072) (65536) (131072) (917504) (131072) (131072) s3_tree_361 = true := c_94

end DualSmale
