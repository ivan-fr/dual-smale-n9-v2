import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-983040) (589824) (65536) (65536) (131072) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨158,-30⟩ ⟨-1,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨188,-26⟩ ⟨0,0⟩ 4))
private theorem c_1 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (32768) (-1015808) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨130,-16⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨116,-12⟩ ⟨-1,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨142,-32⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-1,0⟩ ⟨126,-24⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,-28⟩ ⟨0,0⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨160,-40⟩ ⟨0,0⟩ 4))
private theorem c_2 : checkTwoVarTree false (-868352) (532480) (16384) (8192) (32768) (-1015808) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨138,-18⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨122,-12⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨152,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-48⟩ ⟨0,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2))
private theorem c_3 : checkTwoVarTree false (-868352) (548864) (16384) (8192) (32768) (-1015808) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (32768) (-1015808) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (32768) (-1015808) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨168,18⟩ ⟨0,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨128,56⟩ ⟨0,0⟩ 4))
private theorem c_6 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (98304) (-1015808) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-38⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨120,-36⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,-24⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-36⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,-32⟩ ⟨0,0⟩ 6))) (.leaf ⟨-1,0⟩ ⟨152,-46⟩ ⟨0,0⟩ 5))
private theorem c_7 : checkTwoVarTree false (-868352) (532480) (16384) (8192) (98304) (-1015808) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨168,-50⟩ ⟨0,0⟩ 3))
private theorem c_8 : checkTwoVarTree false (-868352) (548864) (16384) (8192) (98304) (-1015808) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (98304) (-1015808) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (98304) (-1015808) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitX3 t_5 t_10
private theorem c_11 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (65536) (-1015808) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_12 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (65536) (-950272) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (65536) (-983040) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨142,-20⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨176,-46⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨176,-56⟩ ⟨0,0⟩ 4))))
private theorem c_14 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (65536) (-1015808) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_15 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (65536) (-950272) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (65536) (-983040) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (65536) (-983040) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 (.splitY3 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨196,8⟩ 8)) .skip)) (.splitY3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-36⟩ ⟨0,0⟩ 3) .skip)) .skip))) (.leaf ⟨130,-10⟩ ⟨0,1⟩ ⟨0,6⟩ 3)) (.splitY3 (.splitX3 (.splitY3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-28⟩ ⟨0,0⟩ 3) .skip)) .skip)) .skip) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4))) (.leaf ⟨134,16⟩ ⟨0,1⟩ ⟨-2,2⟩ 3))
private theorem c_18 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (65536) (-983040) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-38⟩ ⟨0,0⟩ 4) .skip)) (.leaf ⟨-1,0⟩ ⟨142,-10⟩ ⟨-1,0⟩ 4)) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨134,-12⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨122,-8⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-16⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,-8⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,-1⟩ ⟨126,58⟩ ⟨0,0⟩ 4)))
private theorem c_19 : checkTwoVarTree false (-835584) (573440) (16384) (16384) (32768) (-1015808) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 .skip (.leaf ⟨144,-4⟩ ⟨0,1⟩ ⟨0,6⟩ 2))
private theorem c_20 : checkTwoVarTree false (-802816) (573440) (16384) (16384) (32768) (-1015808) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (32768) (-1015808) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-38⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-38⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨152,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨122,-32⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨152,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-20⟩ ⟨-1,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨164,-74⟩ ⟨0,0⟩ 3)))
private theorem c_22 : checkTwoVarTree false (-835584) (573440) (16384) (16384) (98304) (-1015808) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 .skip (.leaf ⟨130,0⟩ ⟨0,1⟩ ⟨-2,3⟩ 2))
private theorem c_23 : checkTwoVarTree false (-802816) (573440) (16384) (16384) (98304) (-1015808) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (98304) (-1015808) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX3 t_21 t_24
private theorem c_25 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (65536) (-1015808) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)
private theorem c_26 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (65536) (-950272) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (65536) (-983040) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_18 t_27
private theorem c_28 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (65536) (-983040) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_18 c_27
private def t_29 : TwoVarTree := .splitX2 t_17 t_28
private theorem c_29 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (65536) (-983040) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_17 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨168,-52⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨138,66⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-32⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-44⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨144,-24⟩ ⟨0,0⟩ 8)) (.leaf ⟨-1,0⟩ ⟨160,-32⟩ ⟨0,0⟩ 4))))
private theorem c_30 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (163840) (-1015808) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨168,-48⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_31 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (229376) (-1015808) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-42⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨116,-16⟩ ⟨0,0⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨144,-24⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨142,-16⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨152,-34⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨138,-16⟩ ⟨0,0⟩ 5))))
private theorem c_32 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (229376) (-1015808) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (229376) (-1015808) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX3 t_30 t_33
private theorem c_34 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (196608) (-1015808) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5)
private theorem c_35 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (196608) (-950272) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (196608) (-983040) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.leaf ⟨-1,0⟩ ⟨160,-36⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨184,-48⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leaf ⟨-1,0⟩ ⟨160,-16⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨-1,0⟩ ⟨176,-34⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))))
private theorem c_37 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (196608) (-1015808) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))))
private theorem c_38 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (196608) (-950272) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (196608) (-983040) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (196608) (-983040) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.splitY3 .skip (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-28⟩ ⟨0,0⟩ 3) (.leaf ⟨130,-10⟩ ⟨0,1⟩ ⟨-1,8⟩ 3)) (.leaf ⟨144,-40⟩ ⟨0,1⟩ ⟨0,12⟩ 5)) (.splitX3 (.leaf ⟨134,-22⟩ ⟨0,1⟩ ⟨-1,4⟩ 2) (.leaf ⟨144,-44⟩ ⟨0,1⟩ ⟨-1,8⟩ 3))) .skip))
private theorem c_41 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (163840) (-1015808) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨108,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-16⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-8⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨112,-32⟩ ⟨0,0⟩ 2))))) .skip) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨130,24⟩ ⟨-1,0⟩ 4) .skip)) .skip)))
private theorem c_42 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (229376) (-1015808) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX3 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (196608) (-1015808) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.leaf ⟨170,-24⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_44 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (196608) (-950272) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (196608) (-983040) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-40⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨136,-8⟩ ⟨0,1⟩ ⟨-1,12⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨138,-40⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨132,-32⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5))) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 8)))
private theorem c_46 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (163840) (-1015808) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-40⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨128,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨128,-6⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,-32⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨164,-24⟩ ⟨-1,0⟩ 2))))))
private theorem c_47 : checkTwoVarTree false (-835584) (565248) (16384) (8192) (229376) (-1015808) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-32⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨134,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨160,-40⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,-48⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨124,24⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨128,32⟩ ⟨0,0⟩ 3)))))
private theorem c_48 : checkTwoVarTree false (-835584) (581632) (16384) (8192) (229376) (-1015808) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-835584) (573440) (16384) (16384) (229376) (-1015808) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨148,-18⟩ ⟨0,1⟩ ⟨0,0⟩ 6)) (.splitY3 .skip (.leaf ⟨172,-60⟩ ⟨0,1⟩ ⟨0,0⟩ 2))))
private theorem c_50 : checkTwoVarTree false (-802816) (573440) (16384) (16384) (229376) (-1015808) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (229376) (-1015808) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_46 t_51
private theorem c_52 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (196608) (-1015808) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_46 c_51
private def t_53 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)
private theorem c_53 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (196608) (-950272) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (196608) (-983040) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_45 t_54
private theorem c_55 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (196608) (-983040) (65536) (65536) t_55 = true := combine_splitY2 (by decide) c_45 c_54
private def t_56 : TwoVarTree := .splitX2 t_40 t_55
private theorem c_56 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (196608) (-983040) (65536) (65536) t_56 = true := combine_splitX2 (by decide) c_40 c_55
private def t_57 : TwoVarTree := .splitX3 t_29 t_56
private theorem c_57 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (131072) (-983040) (131072) (65536) t_57 = true := combine_splitX3 (by decide) c_29 c_56
private def t_58 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_58 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (131072) (-851968) (131072) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (131072) (-917504) (131072) (131072) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨200,-66⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_60 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (65536) (-983040) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨152,-16⟩ ⟨-1,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨144,-14⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨0,-1⟩ ⟨128,84⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_61 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (32768) (-1015808) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨130,-10⟩ ⟨0,1⟩ ⟨0,4⟩ 2)) (.splitY3 .skip (.leaf ⟨128,-4⟩ ⟨0,1⟩ ⟨0,6⟩ 2))) (.leaf ⟨-1,0⟩ ⟨136,-12⟩ ⟨-1,0⟩ 5)) (.leaf ⟨132,-20⟩ ⟨0,1⟩ ⟨0,4⟩ 6))
private theorem c_62 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (32768) (-1015808) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (32768) (-1015808) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨150,-32⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨140,-36⟩ ⟨0,0⟩ 8)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,-1⟩ ⟨112,72⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨130,-2⟩ ⟨0,1⟩ ⟨0,8⟩ 2)) .skip) (.leaf ⟨154,-24⟩ ⟨0,1⟩ ⟨-2,3⟩ 3)) (.leaf ⟨140,-24⟩ ⟨0,1⟩ ⟨0,4⟩ 6)))
private theorem c_64 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (98304) (-1015808) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (65536) (-1015808) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 1)
private theorem c_66 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (65536) (-950272) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (65536) (-983040) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨134,-12⟩ ⟨0,1⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_68 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (65536) (-983040) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (65536) (-983040) (65536) (65536) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_60 t_69
private theorem c_70 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (65536) (-983040) (65536) (65536) t_70 = true := combine_splitX2 (by decide) c_60 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_71 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (196608) (-983040) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨152,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨148,-28⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨142,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨152,-36⟩ ⟨-1,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,-1⟩ ⟨100,72⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_72 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (163840) (-1015808) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 .skip (.leaf ⟨154,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-30⟩ ⟨-1,0⟩ 2) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨150,-30⟩ ⟨-1,0⟩ 2) .skip)) (.leaf ⟨-1,0⟩ ⟨160,-36⟩ ⟨-1,0⟩ 6)))
private theorem c_73 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (163840) (-1015808) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (163840) (-1015808) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨134,-32⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,-32⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨126,-32⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨122,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨136,32⟩ ⟨0,0⟩ 3))))
private theorem c_75 : checkTwoVarTree false (-835584) (598016) (16384) (8192) (229376) (-1015808) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,-24⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨0,-1⟩ ⟨98,26⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨122,-24⟩ ⟨0,0⟩ 5)))
private theorem c_76 : checkTwoVarTree false (-835584) (614400) (16384) (8192) (229376) (-1015808) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (229376) (-1015808) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨152,-24⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨126,32⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨128,8⟩ ⟨0,0⟩ 2))) .skip))) (.splitY3 .skip (.splitX3 (.leaf ⟨154,-26⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨124,32⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨128,22⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨118,42⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨146,26⟩ ⟨-1,0⟩ 3))))))
private theorem c_78 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (229376) (-1015808) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (229376) (-1015808) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX3 t_74 t_79
private theorem c_80 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (196608) (-1015808) (65536) (32768) t_80 = true := combine_splitX3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)
private theorem c_81 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (196608) (-950272) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (196608) (-983040) (65536) (65536) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_83 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (163840) (-1015808) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨132,-12⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨162,-16⟩ ⟨-1,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨134,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨174,-4⟩ ⟨-1,0⟩ 2))) (.leaf ⟨-1,0⟩ ⟨140,-16⟩ ⟨0,0⟩ 4)))
private theorem c_84 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (163840) (-1015808) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (163840) (-1015808) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY2 (.leaf ⟨0,-1⟩ ⟨98,26⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_86 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (229376) (-1015808) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨170,-8⟩ ⟨-1,0⟩ 4) .skip) (.splitX3 (.leaf ⟨-1,0⟩ ⟨180,18⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨186,20⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨174,16⟩ ⟨-1,0⟩ 2)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-20⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7)))
private theorem c_87 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (229376) (-1015808) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (229376) (-1015808) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX3 t_85 t_88
private theorem c_89 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (196608) (-1015808) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)))
private theorem c_90 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (196608) (-950272) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (196608) (-983040) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_82 t_91
private theorem c_92 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (196608) (-983040) (65536) (65536) t_92 = true := combine_splitY2 (by decide) c_82 c_91
private def t_93 : TwoVarTree := .splitX2 t_71 t_92
private theorem c_93 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (196608) (-983040) (65536) (65536) t_93 = true := combine_splitX2 (by decide) c_71 c_92
private def t_94 : TwoVarTree := .splitX3 t_70 t_93
private theorem c_94 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (131072) (-983040) (131072) (65536) t_94 = true := combine_splitX3 (by decide) c_70 c_93
private def t_95 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_95 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (131072) (-851968) (131072) (65536) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (131072) (-917504) (131072) (131072) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY2 t_59 t_96
private theorem c_97 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (131072) (-917504) (131072) (131072) t_97 = true := combine_splitY2 (by decide) c_59 c_96
private def t_98 : TwoVarTree := .splitX2 t_0 t_97
private theorem c_98 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (131072) (-917504) (131072) (131072) t_98 = true := combine_splitX2 (by decide) c_0 c_97

def s2_tree_58 : TwoVarTree := t_98
theorem s2_cert_58 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (131072) (-917504) (131072) (131072) s2_tree_58 = true := c_98

end DualSmale
