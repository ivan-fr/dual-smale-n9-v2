import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (589824) (-851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (557056) (-884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,20⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨118,16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨102,10⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨92,-16⟩ ⟨0,0⟩ 4))))
private theorem c_2 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (557056) (-884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,-12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,-8⟩ ⟨0,0⟩ 2))))
private theorem c_3 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (557056) (-884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (557056) (-884736) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (557056) (-884736) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 .skip (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) .skip))))
private theorem c_6 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (622592) (-884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (589824) (-884736) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_8 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (557056) (-819200) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)
private theorem c_9 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (622592) (-819200) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨84,-18⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,127⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨132,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨104,32⟩ ⟨0,0⟩ 3))))
private theorem c_10 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (622592) (-819200) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨112,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,6⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨104,44⟩ ⟨0,0⟩ 2))))
private theorem c_11 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (622592) (-819200) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (622592) (-819200) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (622592) (-819200) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX3 t_8 t_13
private theorem c_14 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (589824) (-819200) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (589824) (-851968) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_16 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (557056) (-884736) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_17 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (622592) (-884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (589824) (-884736) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_19 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (557056) (-819200) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_20 : checkTwoVarTree false (-966656) (442368) (16384) (16384) (622592) (-819200) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨128,8⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,-1⟩ ⟨124,48⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨110,40⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,-1⟩ ⟨128,60⟩ ⟨0,0⟩ 4)))
private theorem c_21 : checkTwoVarTree false (-933888) (442368) (16384) (16384) (622592) (-819200) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (622592) (-819200) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX3 t_19 t_22
private theorem c_23 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (589824) (-819200) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY3 t_18 t_23
private theorem c_24 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (589824) (-851968) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitY2 t_15 t_24
private theorem c_25 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (589824) (-851968) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_15 c_24
private def t_26 : TwoVarTree := .splitX2 t_0 t_25
private theorem c_26 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (589824) (-851968) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_0 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree false (-1015808) (491520) (32768) (32768) (589824) (-851968) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))))
private theorem c_28 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (589824) (-884736) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))))
private theorem c_29 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (589824) (-819200) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (589824) (-851968) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) .skip))) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) .skip))))
private theorem c_31 : checkTwoVarTree false (-950272) (507904) (32768) (16384) (589824) (-851968) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-950272) (491520) (32768) (32768) (589824) (-851968) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_27 t_32
private theorem c_33 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (589824) (-851968) (65536) (65536) t_33 = true := combine_splitX2 (by decide) c_27 c_32
private def t_34 : TwoVarTree := .splitY2 t_26 t_33
private theorem c_34 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (589824) (-851968) (65536) (65536) t_34 = true := combine_splitY2 (by decide) c_26 c_33
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨106,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) .skip)) .skip) (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨-1,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))) (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-40⟩ ⟨-1,1⟩ 4) .skip) .skip)))) .skip))
private theorem c_35 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (557056) (-901120) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨92,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨80,-16⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨84,-10⟩ ⟨0,0⟩ 4) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨112,50⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨88,0⟩ ⟨0,0⟩ 2)))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,18⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨88,0⟩ ⟨0,0⟩ 6)))) .skip))
private theorem c_36 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (540672) (-868352) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨104,46⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨92,0⟩ ⟨0,0⟩ 3) .skip)) .skip)))
private theorem c_37 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (573440) (-868352) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (557056) (-868352) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (557056) (-868352) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (557056) (-868352) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨106,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨112,36⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨104,10⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨120,-16⟩ ⟨-1,1⟩ 5)) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨132,18⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-10⟩ ⟨-1,1⟩ 6))))
private theorem c_41 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (557056) (-868352) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨19,80⟩ 4)) .skip)
private theorem c_42 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (557056) (-868352) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (557056) (-868352) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨106,0⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨100,4⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))
private theorem c_44 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (557056) (-868352) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨112,-48⟩ ⟨-1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,1⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨108,-44⟩ ⟨-1,1⟩ 4)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨112,-48⟩ ⟨-1,1⟩ 3)))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨88,4⟩ ⟨-1,0⟩ 4)) .skip))
private theorem c_45 : checkTwoVarTree false (-868352) (499712) (16384) (8192) (557056) (-868352) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-48⟩ ⟨-1,1⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨120,-40⟩ ⟨-1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨112,-32⟩ ⟨-1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨116,-10⟩ ⟨-1,1⟩ 3) .skip))
private theorem c_46 : checkTwoVarTree false (-868352) (516096) (16384) (8192) (557056) (-868352) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (557056) (-868352) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (557056) (-868352) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY2 t_43 t_48
private theorem c_49 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (557056) (-868352) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨104,-4⟩ ⟨0,0⟩ ⟨19,65⟩ 3)) .skip)) .skip)
private theorem c_50 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (557056) (-868352) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (557056) (-868352) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_40 t_51
private theorem c_52 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (557056) (-868352) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_40 c_51
private def t_53 : TwoVarTree := .splitY3 t_35 t_52
private theorem c_53 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (557056) (-884736) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_35 c_52
private def t_54 : TwoVarTree := (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitX3 (.leaf ⟨12,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip)) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨11,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) .skip)) .skip)))
private theorem c_54 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (622592) (-884736) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (589824) (-884736) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,69⟩ 5) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨80,-16⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨108,40⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨98,42⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨102,40⟩ ⟨0,0⟩ 2))))) .skip)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,43⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,43⟩ 4)))
private theorem c_56 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (557056) (-819200) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨104,0⟩ ⟨0,0⟩ 8) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨112,8⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨96,40⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨144,-40⟩ ⟨0,1⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_57 : checkTwoVarTree false (-901120) (434176) (16384) (8192) (557056) (-819200) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,18⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨84,-4⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_58 : checkTwoVarTree false (-901120) (450560) (16384) (8192) (557056) (-819200) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-901120) (442368) (16384) (16384) (557056) (-819200) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨126,-2⟩ ⟨0,0⟩ ⟨21,69⟩ 5) (.splitY3 .skip (.leaf ⟨18,-2⟩ ⟨0,0⟩ ⟨4,11⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,43⟩ 4))
private theorem c_60 : checkTwoVarTree false (-868352) (442368) (16384) (16384) (557056) (-819200) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree false (-884736) (442368) (32768) (16384) (557056) (-819200) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY2 t_56 t_61
private theorem c_62 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (557056) (-819200) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_56 c_61
private def t_63 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨114,-4⟩ ⟨0,0⟩ ⟨15,46⟩ 2) (.leaf ⟨22,7⟩ ⟨0,0⟩ ⟨0,12⟩ 4)))
private theorem c_63 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (557056) (-819200) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (557056) (-819200) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨106,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨112,46⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨108,20⟩ ⟨-1,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_65 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (557056) (-819200) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,69⟩ 5) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨-1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨106,-16⟩ ⟨-1,1⟩ 7)) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,44⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,35⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,64⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,44⟩ 4)))
private theorem c_66 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (557056) (-819200) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (557056) (-819200) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))
private theorem c_68 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (557056) (-819200) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨130,-12⟩ ⟨-1,1⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,64⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,64⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)))
private theorem c_69 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (557056) (-819200) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (557056) (-819200) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (557056) (-819200) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨43,9⟩ ⟨0,0⟩ ⟨0,24⟩ 7) (.leaf ⟨144,-2⟩ ⟨0,0⟩ ⟨21,70⟩ 5)) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,64⟩ 6) .skip))) (.splitX3 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨15,47⟩ 2) (.leaf ⟨98,-4⟩ ⟨0,0⟩ ⟨16,43⟩ 3)))
private theorem c_72 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (557056) (-819200) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (557056) (-819200) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_64 t_73
private theorem c_74 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (557056) (-819200) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_64 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨3,95⟩ 5)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨100,40⟩ ⟨0,0⟩ 7) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨86,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨152,12⟩ ⟨-1,0⟩ 5))) .skip)) .skip)
private theorem c_75 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (622592) (-835584) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,69⟩ 3) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨132,2⟩ ⟨0,0⟩ ⟨18,99⟩ 3)) .skip) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨92,32⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨94,40⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨34,0⟩ ⟨0,0⟩ ⟨4,25⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨106,-32⟩ ⟨-1,1⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨100,-34⟩ ⟨-1,1⟩ 3)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨108,-32⟩ ⟨-1,1⟩ 3))))) .skip)))
private theorem c_76 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (622592) (-802816) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (622592) (-819200) (32768) (32768) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .skip
private theorem c_78 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (622592) (-819200) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (622592) (-819200) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨92,-4⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,93⟩ 6) (.leaf ⟨0,0⟩ ⟨106,-20⟩ ⟨-1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-6⟩ ⟨-1,1⟩ 3) .skip)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-32⟩ ⟨-1,1⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨104,-24⟩ ⟨-1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨112,-24⟩ ⟨-1,1⟩ 3)))))
private theorem c_80 : checkTwoVarTree false (-901120) (466944) (16384) (8192) (622592) (-819200) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,28⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨122,-28⟩ ⟨-1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) .skip)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨98,20⟩ ⟨-1,0⟩ 3))))
private theorem c_81 : checkTwoVarTree false (-901120) (483328) (16384) (8192) (622592) (-819200) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (622592) (-819200) (32768) (32768) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,70⟩ 3) (.splitY3 .skip (.leaf ⟨146,2⟩ ⟨0,0⟩ ⟨16,101⟩ 3)))) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨92,-2⟩ ⟨-1,0⟩ 3))) .skip) .skip) (.splitX3 (.leaf ⟨120,-12⟩ ⟨0,0⟩ ⟨28,65⟩ 5) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,18⟩ ⟨-1,-1⟩ 3) .skip))))
private theorem c_83 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (622592) (-819200) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (622592) (-819200) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,14⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))
private theorem c_85 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (622592) (-819200) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨-1,0⟩ 6) .skip) .skip) (.splitX3 (.leaf ⟨120,-18⟩ ⟨0,0⟩ ⟨28,65⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,40⟩ ⟨-1,-1⟩ 5) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨120,48⟩ ⟨-1,-1⟩ 3))))))
private theorem c_86 : checkTwoVarTree false (-868352) (499712) (16384) (8192) (622592) (-819200) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-48⟩ ⟨-1,1⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨90,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨88,4⟩ ⟨-1,0⟩ 3))) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨110,-4⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨102,-4⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨116,44⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨120,48⟩ ⟨-1,-1⟩ 3)))))
private theorem c_87 : checkTwoVarTree false (-868352) (516096) (16384) (8192) (622592) (-819200) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (622592) (-819200) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_85 t_88
private theorem c_89 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (622592) (-819200) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := .splitY2 t_84 t_89
private theorem c_90 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (622592) (-819200) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_84 c_89
private def t_91 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,35⟩ 4) (.splitX2 (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨29,82⟩ 5) .skip)) .skip))
private theorem c_91 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (622592) (-819200) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (622592) (-819200) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitY2 t_79 t_92
private theorem c_93 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (622592) (-819200) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_79 c_92
private def t_94 : TwoVarTree := .splitX3 t_74 t_93
private theorem c_94 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (589824) (-819200) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_74 c_93
private def t_95 : TwoVarTree := .splitY3 t_55 t_94
private theorem c_95 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (589824) (-851968) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_55 c_94
private def t_96 : TwoVarTree := .splitX2 t_34 t_95
private theorem c_96 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (589824) (-851968) (65536) (65536) t_96 = true := combine_splitX2 (by decide) c_34 c_95

def s2_tree_36 : TwoVarTree := t_96
theorem s2_cert_36 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (589824) (-851968) (65536) (65536) s2_tree_36 = true := c_96

end DualSmale
