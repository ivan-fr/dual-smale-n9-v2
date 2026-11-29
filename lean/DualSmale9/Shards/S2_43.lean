import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (589824) (-720896) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_1 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (589824) (-720896) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_2 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (589824) (-720896) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (589824) (-720896) (65536) (65536) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (589824) (-720896) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (720896) (-720896) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_6 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (688128) (-753664) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨126,32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-2⟩ ⟨144,64⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨112,4⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨102,-8⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨88,-8⟩ ⟨-1,0⟩ 5))))
private theorem c_7 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (688128) (-753664) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨-1,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨80,12⟩ ⟨-1,0⟩ 4))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨120,52⟩ ⟨-1,-1⟩ 3))))
private theorem c_8 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (688128) (-753664) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (688128) (-753664) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (688128) (-753664) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨49,118⟩ 5) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,46⟩ ⟨-1,-1⟩ 3)) .skip))))
private theorem c_11 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (753664) (-753664) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (720896) (-753664) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_13 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (688128) (-688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))
private theorem c_14 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (753664) (-688128) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,95⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨59,113⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨148,-12⟩ ⟨0,0⟩ ⟨52,93⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨59,114⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,61⟩ 2))))
private theorem c_15 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (753664) (-688128) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (753664) (-688128) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (720896) (-688128) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitY3 t_12 t_17
private theorem c_18 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (720896) (-720896) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_12 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_19 : checkTwoVarTree false (-966656) (442368) (16384) (16384) (688128) (-753664) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨102,2⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨-1,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6))
private theorem c_20 : checkTwoVarTree false (-933888) (442368) (16384) (16384) (688128) (-753664) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (688128) (-753664) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7))))
private theorem c_22 : checkTwoVarTree false (-966656) (442368) (16384) (16384) (753664) (-753664) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨124,48⟩ ⟨-1,-1⟩ 6) .skip) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-1⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨55,116⟩ 2))))
private theorem c_23 : checkTwoVarTree false (-933888) (442368) (16384) (16384) (753664) (-753664) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (753664) (-753664) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX3 t_21 t_24
private theorem c_25 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (720896) (-753664) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_26 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (688128) (-688128) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,54⟩ ⟨-1,-1⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨94,-6⟩ ⟨-1,-1⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 7))))
private theorem c_27 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (753664) (-688128) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (720896) (-688128) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY3 t_25 t_28
private theorem c_29 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (720896) (-720896) (65536) (65536) t_29 = true := combine_splitY3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY2 t_18 t_29
private theorem c_30 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (720896) (-720896) (65536) (65536) t_30 = true := combine_splitY2 (by decide) c_18 c_29
private def t_31 : TwoVarTree := .splitX2 t_5 t_30
private theorem c_31 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (720896) (-720896) (65536) (65536) t_31 = true := combine_splitX2 (by decide) c_5 c_30
private def t_32 : TwoVarTree := .splitX3 t_4 t_31
private theorem c_32 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (655360) (-720896) (131072) (65536) t_32 = true := combine_splitX3 (by decide) c_4 c_31
private def t_33 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)))
private theorem c_33 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (655360) (-589824) (131072) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (655360) (-655360) (131072) (131072) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree false (-1015808) (491520) (32768) (32768) (589824) (-720896) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_36 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (589824) (-720896) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_37 : checkTwoVarTree false (-950272) (507904) (32768) (16384) (589824) (-720896) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-950272) (491520) (32768) (32768) (589824) (-720896) (65536) (65536) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_35 t_38
private theorem c_39 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (589824) (-720896) (65536) (65536) t_39 = true := combine_splitX2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree false (-1015808) (491520) (32768) (32768) (720896) (-720896) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)))))
private theorem c_41 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (720896) (-720896) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))))
private theorem c_42 : checkTwoVarTree false (-950272) (507904) (32768) (16384) (720896) (-720896) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-950272) (491520) (32768) (32768) (720896) (-720896) (65536) (65536) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_40 t_43
private theorem c_44 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (720896) (-720896) (65536) (65536) t_44 = true := combine_splitX2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitX3 t_39 t_44
private theorem c_45 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (655360) (-720896) (131072) (65536) t_45 = true := combine_splitX3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_46 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (655360) (-589824) (131072) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (655360) (-655360) (131072) (131072) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY2 t_34 t_47
private theorem c_48 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (655360) (-655360) (131072) (131072) t_48 = true := combine_splitY2 (by decide) c_34 c_47
private def t_49 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_49 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (557056) (-753664) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨19,43⟩ 2) (.leaf ⟨58,10⟩ ⟨0,0⟩ ⟨7,35⟩ 5)) (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,22⟩ 4) (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨11,22⟩ 6)))
private theorem c_50 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (622592) (-753664) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨126,-48⟩ ⟨-1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨108,-40⟩ ⟨-1,1⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,1⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)))
private theorem c_51 : checkTwoVarTree false (-901120) (442368) (16384) (16384) (622592) (-753664) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨102,0⟩ ⟨0,0⟩ ⟨19,43⟩ 2) (.leaf ⟨124,20⟩ ⟨0,0⟩ ⟨14,71⟩ 3)) (.leaf ⟨62,-4⟩ ⟨0,0⟩ ⟨11,22⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨104,-2⟩ ⟨0,0⟩ ⟨19,43⟩ 2) (.leaf ⟨126,24⟩ ⟨0,0⟩ ⟨14,71⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,22⟩ 6)))
private theorem c_52 : checkTwoVarTree false (-868352) (442368) (16384) (16384) (622592) (-753664) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-884736) (442368) (32768) (16384) (622592) (-753664) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY2 t_50 t_53
private theorem c_54 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (622592) (-753664) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨104,-4⟩ ⟨0,0⟩ ⟨20,43⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_55 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (622592) (-753664) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (622592) (-753664) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,43⟩ 2) (.leaf ⟨128,30⟩ ⟨0,0⟩ ⟨12,71⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,22⟩ 8)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨68,-8⟩ ⟨0,0⟩ ⟨17,33⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))))
private theorem c_57 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (622592) (-753664) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,40⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,41⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2))))
private theorem c_58 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (622592) (-753664) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (622592) (-753664) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨19,44⟩ 2) (.leaf ⟨116,6⟩ ⟨0,0⟩ ⟨21,56⟩ 4)) (.leaf ⟨124,16⟩ ⟨0,0⟩ ⟨12,41⟩ 4))
private theorem c_60 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (622592) (-753664) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (622592) (-753664) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY2 t_56 t_61
private theorem c_62 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (622592) (-753664) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_56 c_61
private def t_63 : TwoVarTree := .splitX3 t_49 t_62
private theorem c_63 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (589824) (-753664) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_49 c_62
private def t_64 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_64 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (589824) (-688128) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (589824) (-720896) (65536) (65536) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨70,-137⟩ ⟨0,0⟩ ⟨128,12⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,101⟩ 3)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨102,-40⟩ ⟨-1,1⟩ 5) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨98,-10⟩ ⟨-1,1⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-4⟩ ⟨-1,1⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨152,-8⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨80,8⟩ ⟨-1,0⟩ 3)))) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-52⟩ ⟨-1,1⟩ 3) .skip)) .skip)))
private theorem c_66 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (688128) (-770048) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,71⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨144,-8⟩ ⟨0,0⟩ ⟨41,96⟩ 5) .skip) (.leaf ⟨152,-4⟩ ⟨0,0⟩ ⟨38,97⟩ 8)))
private theorem c_67 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (688128) (-737280) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (688128) (-753664) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .skip
private theorem c_69 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (688128) (-753664) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (688128) (-753664) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,20⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨90,16⟩ ⟨-1,0⟩ 3)) (.leaf ⟨144,6⟩ ⟨0,0⟩ ⟨37,123⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨88,-26⟩ ⟨-1,0⟩ 3))))
private theorem c_71 : checkTwoVarTree false (-901120) (466944) (16384) (8192) (688128) (-753664) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨140,34⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨124,32⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,42⟩ ⟨-1,-1⟩ 2))))
private theorem c_72 : checkTwoVarTree false (-901120) (483328) (16384) (8192) (688128) (-753664) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (688128) (-753664) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨106,6⟩ ⟨0,0⟩ ⟨19,67⟩ 2)) .skip) (.splitX3 (.leaf ⟨48,4⟩ ⟨0,0⟩ ⟨7,24⟩ 2) (.leaf ⟨52,0⟩ ⟨0,0⟩ ⟨11,32⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,48⟩ ⟨-1,-1⟩ 5) .skip) .skip) (.splitX3 (.leaf ⟨148,16⟩ ⟨0,0⟩ ⟨21,72⟩ 2) (.leaf ⟨52,-4⟩ ⟨0,0⟩ ⟨11,32⟩ 4))))
private theorem c_74 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (688128) (-753664) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (688128) (-753664) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨100,-24⟩ ⟨-1,0⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,-4⟩ ⟨-1,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)))
private theorem c_76 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (688128) (-753664) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,32⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨112,42⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,64⟩ 2))) .skip) (.splitX3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨23,39⟩ 2) (.leaf ⟨54,-2⟩ ⟨0,0⟩ ⟨11,32⟩ 3)))
private theorem c_77 : checkTwoVarTree false (-868352) (499712) (16384) (8192) (688128) (-753664) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,64⟩ 2) (.leaf ⟨30,-1⟩ ⟨0,0⟩ ⟨8,23⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨104,-28⟩ ⟨-1,0⟩ 6) (.leaf ⟨112,-6⟩ ⟨0,0⟩ ⟨22,65⟩ 3)))
private theorem c_78 : checkTwoVarTree false (-868352) (516096) (16384) (8192) (688128) (-753664) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (688128) (-753664) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX2 t_76 t_79
private theorem c_80 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (688128) (-753664) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := .splitY2 t_75 t_80
private theorem c_81 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (688128) (-753664) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_75 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨8,0⟩ ⟨0,0⟩ ⟨1,4⟩ 3)) .skip) (.splitX3 (.leaf ⟨23,11⟩ ⟨0,0⟩ ⟨0,12⟩ 3) (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨23,65⟩ 6)))
private theorem c_82 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (688128) (-753664) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (688128) (-753664) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_70 t_83
private theorem c_84 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (688128) (-753664) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_70 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨64,-14⟩ ⟨0,0⟩ ⟨35,45⟩ 6) .skip)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨62,-1⟩ ⟨0,0⟩ ⟨23,60⟩ 3) .skip) (.splitY2 (.splitX3 (.leaf ⟨128,-24⟩ ⟨0,0⟩ ⟨53,91⟩ 4) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨44,91⟩ 3) (.leaf ⟨35,-56⟩ ⟨0,0⟩ ⟨64,4⟩ 2)) (.splitX3 (.leaf ⟨0,1⟩ ⟨92,12⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨124,32⟩ ⟨-1,-1⟩ 4))) (.splitX3 (.leaf ⟨128,4⟩ ⟨0,0⟩ ⟨33,92⟩ 3) .skip)))) .skip))
private theorem c_85 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (753664) (-753664) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (720896) (-753664) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,22⟩ 5)))
private theorem c_87 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (688128) (-688128) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨36,3⟩ ⟨0,0⟩ ⟨8,24⟩ 5) (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨55,97⟩ 3)) (.splitX3 (.leaf ⟨110,-20⟩ ⟨0,0⟩ ⟨37,42⟩ 2) (.leaf ⟨83,-146⟩ ⟨0,0⟩ ⟨112,0⟩ 3))) .skip)
private theorem c_88 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (753664) (-688128) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨28,63⟩ 3) (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨23,45⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨17,31⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,63⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨23,45⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨58,0⟩ ⟨0,0⟩ ⟨17,31⟩ 2))))
private theorem c_89 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (753664) (-688128) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨28,63⟩ 3) .skip) (.splitX3 (.leaf ⟨34,4⟩ ⟨0,0⟩ ⟨7,14⟩ 2) (.leaf ⟨60,-145⟩ ⟨0,0⟩ ⟨96,-8⟩ 2)))
private theorem c_90 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (753664) (-688128) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (753664) (-688128) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨92,8⟩ ⟨-1,-1⟩ 3) (.leaf ⟨64,-4⟩ ⟨0,0⟩ ⟨23,45⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨58,-2⟩ ⟨0,0⟩ ⟨17,31⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-38⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨120,38⟩ ⟨-1,-1⟩ 8)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨126,24⟩ ⟨-1,-1⟩ 5))))
private theorem c_92 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (753664) (-688128) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,61⟩ 5) (.splitX3 (.leaf ⟨108,16⟩ ⟨0,0⟩ ⟨21,42⟩ 2) (.leaf ⟨122,0⟩ ⟨0,0⟩ ⟨35,62⟩ 2)))
private theorem c_93 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (753664) (-688128) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (753664) (-688128) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_91 t_94
private theorem c_95 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (753664) (-688128) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨26,-159⟩ ⟨0,0⟩ ⟨96,-20⟩ 4) .skip) (.splitX3 (.leaf ⟨108,14⟩ ⟨0,0⟩ ⟨21,42⟩ 2) (.leaf ⟨41,-72⟩ ⟨0,0⟩ ⟨48,0⟩ 3)))
private theorem c_96 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (753664) (-688128) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (753664) (-688128) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitY2 t_88 t_97
private theorem c_98 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (753664) (-688128) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_88 c_97
private def t_99 : TwoVarTree := .splitX3 t_87 t_98
private theorem c_99 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (720896) (-688128) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_87 c_98
private def t_100 : TwoVarTree := .splitY3 t_86 t_99
private theorem c_100 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (720896) (-720896) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_86 c_99
private def t_101 : TwoVarTree := .splitX3 t_65 t_100
private theorem c_101 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (655360) (-720896) (131072) (65536) t_101 = true := combine_splitX3 (by decide) c_65 c_100
private def t_102 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,12⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,21⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_102 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (655360) (-589824) (131072) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (655360) (-655360) (131072) (131072) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX2 t_48 t_103
private theorem c_104 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (655360) (-655360) (131072) (131072) t_104 = true := combine_splitX2 (by decide) c_48 c_103

def s2_tree_43 : TwoVarTree := t_104
theorem s2_cert_43 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (655360) (-655360) (131072) (131072) s2_tree_43 = true := c_104

end DualSmale
