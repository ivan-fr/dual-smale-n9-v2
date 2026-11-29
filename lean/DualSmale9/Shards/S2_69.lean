import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-983040) (589824) (65536) (65536) (655360) (-851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))
private theorem c_1 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (557056) (-884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨126,-48⟩ ⟨-1,1⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨110,16⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨122,-32⟩ ⟨-1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-2⟩ ⟨-1,1⟩ 4))))
private theorem c_2 : checkTwoVarTree false (-868352) (532480) (16384) (8192) (557056) (-884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-32⟩ ⟨-1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,-36⟩ ⟨-1,1⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6)))
private theorem c_3 : checkTwoVarTree false (-868352) (548864) (16384) (8192) (557056) (-884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (557056) (-884736) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (557056) (-884736) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-12⟩ ⟨-1,1⟩ 3) .skip) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) .skip) .skip))))
private theorem c_6 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (622592) (-884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (589824) (-884736) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)))
private theorem c_8 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (557056) (-819200) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6)
private theorem c_9 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (622592) (-819200) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨96,14⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,4⟩ ⟨-1,0⟩ 3) .skip)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨110,4⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,52⟩ ⟨-1,-1⟩ 3))))
private theorem c_10 : checkTwoVarTree false (-868352) (532480) (16384) (8192) (622592) (-819200) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨108,-30⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,68⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨-1,-1⟩ 3))))
private theorem c_11 : checkTwoVarTree false (-868352) (548864) (16384) (8192) (622592) (-819200) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (622592) (-819200) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (622592) (-819200) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX3 t_8 t_13
private theorem c_14 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (589824) (-819200) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (589824) (-851968) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) .skip)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))))
private theorem c_16 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (589824) (-884736) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 7))
private theorem c_17 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (557056) (-819200) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨2,23⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-6⟩ ⟨-1,0⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))))
private theorem c_18 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (622592) (-819200) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (589824) (-819200) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_16 t_19
private theorem c_20 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (589824) (-851968) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .splitY2 t_15 t_20
private theorem c_21 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (589824) (-851968) (65536) (65536) t_21 = true := combine_splitY2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨118,-32⟩ ⟨-1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨84,16⟩ ⟨-1,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,16⟩ ⟨-1,0⟩ 4) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨98,82⟩ ⟨-1,-1⟩ 6)))) .skip) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨112,72⟩ ⟨-1,-1⟩ 5) .skip)) .skip))) .skip)
private theorem c_22 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (589824) (-884736) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨100,20⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,64⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_23 : checkTwoVarTree false (-835584) (532480) (16384) (8192) (557056) (-819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,21⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-24⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,28⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,40⟩ ⟨-1,-1⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_24 : checkTwoVarTree false (-835584) (548864) (16384) (8192) (557056) (-819200) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-835584) (540672) (16384) (16384) (557056) (-819200) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨46,0⟩ ⟨0,0⟩ ⟨6,21⟩ 3) (.splitY3 .skip (.leaf ⟨67,0⟩ ⟨0,0⟩ ⟨12,34⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_26 : checkTwoVarTree false (-802816) (540672) (16384) (16384) (557056) (-819200) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (557056) (-819200) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,32⟩ ⟨-1,-1⟩ 7) .skip)) .skip) .skip) (.splitX3 (.leaf ⟨142,-6⟩ ⟨0,0⟩ ⟨29,66⟩ 6) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨120,46⟩ ⟨-1,-1⟩ 3)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,32⟩ ⟨-1,-1⟩ 3))) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,64⟩ 5)) .skip)))
private theorem c_28 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (622592) (-819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (589824) (-819200) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_22 t_29
private theorem c_30 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (589824) (-851968) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_22 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,12⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-40⟩ ⟨-1,0⟩ 3) .skip))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨-1,0⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,-8⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,-6⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-12⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨126,42⟩ ⟨-1,-1⟩ 3)))))
private theorem c_31 : checkTwoVarTree false (-835584) (573440) (16384) (16384) (557056) (-884736) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨106,20⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨122,54⟩ ⟨-1,-1⟩ 4)) .skip)) .skip))
private theorem c_32 : checkTwoVarTree false (-802816) (573440) (16384) (16384) (557056) (-884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (557056) (-884736) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-3,-143⟩ ⟨0,0⟩ ⟨128,-16⟩ 6)) .skip) .skip))
private theorem c_34 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (622592) (-884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (589824) (-884736) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨136,32⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,-12⟩ ⟨-1,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)))
private theorem c_36 : checkTwoVarTree false (-835584) (573440) (16384) (16384) (557056) (-819200) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨12,43⟩ 3) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨124,40⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨118,34⟩ ⟨-1,-1⟩ 7)) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_37 : checkTwoVarTree false (-802816) (565248) (16384) (8192) (557056) (-819200) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨12,43⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨124,32⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,40⟩ ⟨-1,-1⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨118,38⟩ ⟨-1,-1⟩ 5)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨120,52⟩ ⟨-1,-1⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_38 : checkTwoVarTree false (-802816) (581632) (16384) (8192) (557056) (-819200) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-802816) (573440) (16384) (16384) (557056) (-819200) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_36 t_39
private theorem c_40 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (557056) (-819200) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,52⟩ ⟨-1,-1⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,44⟩ ⟨-1,-1⟩ 5))) .skip) (.splitX3 (.leaf ⟨72,-2⟩ ⟨0,0⟩ ⟨14,33⟩ 4) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,8⟩ 6)))
private theorem c_41 : checkTwoVarTree false (-835584) (565248) (16384) (8192) (622592) (-819200) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,12⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨120,40⟩ ⟨-1,-1⟩ 6)) (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨4,93⟩ 7)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,40⟩ 2) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,8⟩ 4)))
private theorem c_42 : checkTwoVarTree false (-835584) (581632) (16384) (8192) (622592) (-819200) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-835584) (573440) (16384) (16384) (622592) (-819200) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨50,8⟩ ⟨0,0⟩ ⟨2,33⟩ 4)) .skip) (.splitX3 (.leaf ⟨120,6⟩ ⟨0,0⟩ ⟨17,56⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,64⟩ 4)))
private theorem c_44 : checkTwoVarTree false (-802816) (573440) (16384) (16384) (622592) (-819200) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (622592) (-819200) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX3 t_40 t_45
private theorem c_46 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (589824) (-819200) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .splitY3 t_35 t_46
private theorem c_47 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (589824) (-851968) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_35 c_46
private def t_48 : TwoVarTree := .splitY2 t_30 t_47
private theorem c_48 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (589824) (-851968) (65536) (65536) t_48 = true := combine_splitY2 (by decide) c_30 c_47
private def t_49 : TwoVarTree := .splitX2 t_21 t_48
private theorem c_49 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (589824) (-851968) (65536) (65536) t_49 = true := combine_splitX2 (by decide) c_21 c_48
private def t_50 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨64,-18⟩ ⟨0,0⟩ ⟨29,46⟩ 5) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,93⟩ 3) (.leaf ⟨55,-119⟩ ⟨0,0⟩ ⟨128,8⟩ 3))))) .skip))
private theorem c_50 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (720896) (-851968) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,93⟩ 3) (.leaf ⟨47,-119⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨104,-24⟩ ⟨-1,0⟩ 6)))) .skip))
private theorem c_51 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (720896) (-851968) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (720896) (-851968) (65536) (65536) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,47⟩ 5) .skip)) .skip)) .skip))
private theorem c_53 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (720896) (-851968) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (720896) (-851968) (65536) (65536) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX3 t_49 t_54
private theorem c_55 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (655360) (-851968) (131072) (65536) t_55 = true := combine_splitX3 (by decide) c_49 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2))))) .skip)
private theorem c_56 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (589824) (-851968) (65536) (65536) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,-10⟩ ⟨-1,1⟩ 3)) (.leaf ⟨19,-125⟩ ⟨0,0⟩ ⟨128,-8⟩ 8)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,10⟩ ⟨-1,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨102,-4⟩ ⟨-1,0⟩ 3))))
private theorem c_57 : checkTwoVarTree false (-835584) (598016) (16384) (8192) (557056) (-884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,0⟩ 2))))
private theorem c_58 : checkTwoVarTree false (-835584) (614400) (16384) (8192) (557056) (-884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (557056) (-884736) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨104,18⟩ ⟨-1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨-1,0⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,48⟩ ⟨-1,-1⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨108,20⟩ ⟨-1,-1⟩ 2)))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨120,56⟩ ⟨-1,-1⟩ 3)) .skip)))
private theorem c_60 : checkTwoVarTree false (-802816) (598016) (16384) (8192) (557056) (-884736) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,2⟩ ⟨-1,0⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-12⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,12⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,26⟩ ⟨-1,-1⟩ 2) .skip)))
private theorem c_61 : checkTwoVarTree false (-802816) (614400) (16384) (8192) (557056) (-884736) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (557056) (-884736) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_59 t_62
private theorem c_63 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (557056) (-884736) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨37,-143⟩ ⟨0,0⟩ ⟨128,10⟩ 5) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨-1,0⟩ 2)) .skip))) .skip)
private theorem c_64 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (622592) (-884736) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (589824) (-884736) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))
private theorem c_66 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (557056) (-819200) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨96,-10⟩ ⟨0,0⟩ ⟨12,43⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-4⟩ ⟨-1,0⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,46⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨120,-6⟩ ⟨0,0⟩ ⟨22,65⟩ 3) (.leaf ⟨0,1⟩ ⟨104,-2⟩ ⟨-1,-1⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_67 : checkTwoVarTree false (-802816) (598016) (16384) (8192) (557056) (-819200) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,43⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨110,-14⟩ ⟨-1,0⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨132,8⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨116,2⟩ ⟨-1,-1⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_68 : checkTwoVarTree false (-802816) (614400) (16384) (8192) (557056) (-819200) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (557056) (-819200) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_66 t_69
private theorem c_70 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (557056) (-819200) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-18⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,50⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨62,-12⟩ ⟨0,0⟩ ⟨20,47⟩ 7)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,65⟩ 3)))
private theorem c_71 : checkTwoVarTree false (-835584) (598016) (16384) (8192) (622592) (-819200) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,47⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,65⟩ 3)))
private theorem c_72 : checkTwoVarTree false (-835584) (614400) (16384) (8192) (622592) (-819200) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-835584) (606208) (16384) (16384) (622592) (-819200) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨120,36⟩ ⟨-1,-1⟩ 4)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨120,54⟩ ⟨-1,-1⟩ 3))) .skip) .skip) (.splitX3 (.leaf ⟨94,0⟩ ⟨0,0⟩ ⟨17,40⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,65⟩ 3)))
private theorem c_74 : checkTwoVarTree false (-802816) (598016) (16384) (8192) (622592) (-819200) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨124,44⟩ ⟨-1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,46⟩ ⟨-1,-1⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨140,-8⟩ ⟨0,0⟩ ⟨26,79⟩ 3)) (.splitY3 .skip (.leaf ⟨140,-10⟩ ⟨0,0⟩ ⟨26,79⟩ 3)))) (.leaf ⟨122,16⟩ ⟨0,0⟩ ⟨9,95⟩ 7)) (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨17,40⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,65⟩ 3)))
private theorem c_75 : checkTwoVarTree false (-802816) (614400) (16384) (8192) (622592) (-819200) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree false (-802816) (606208) (16384) (16384) (622592) (-819200) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (622592) (-819200) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitX3 t_70 t_77
private theorem c_78 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (589824) (-819200) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_70 c_77
private def t_79 : TwoVarTree := .splitY3 t_65 t_78
private theorem c_79 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (589824) (-851968) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_65 c_78
private def t_80 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))
private theorem c_80 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (557056) (-884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-28⟩ ⟨-1,0⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨114,-6⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,4⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨102,-32⟩ ⟨-1,0⟩ 2) (.splitY2 (.leaf ⟨0,0⟩ ⟨126,8⟩ ⟨-1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨128,8⟩ ⟨-1,-1⟩ 3)))))
private theorem c_81 : checkTwoVarTree false (-802816) (630784) (16384) (8192) (557056) (-884736) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,10⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨104,18⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨-1,1⟩ ⟨104,24⟩ ⟨-1,-1⟩ 7)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-42⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨96,-48⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-28⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨104,14⟩ ⟨-1,-1⟩ 2))))
private theorem c_82 : checkTwoVarTree false (-802816) (647168) (16384) (8192) (557056) (-884736) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (557056) (-884736) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_80 t_83
private theorem c_84 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (557056) (-884736) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) .skip)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨-3,93⟩ 5) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨112,44⟩ ⟨0,0⟩ ⟨-17,94⟩ 5) .skip))))
private theorem c_85 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (622592) (-884736) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (589824) (-884736) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2))
private theorem c_87 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (557056) (-819200) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-48⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨110,-10⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨96,-46⟩ ⟨-1,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)))
private theorem c_88 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (557056) (-819200) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (557056) (-819200) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,95⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨8,65⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)))
private theorem c_90 : checkTwoVarTree false (-835584) (638976) (16384) (16384) (622592) (-819200) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,65⟩ 4) (.leaf ⟨124,16⟩ ⟨0,0⟩ ⟨9,95⟩ 6)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,40⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,33⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,65⟩ 3) (.leaf ⟨128,18⟩ ⟨0,0⟩ ⟨8,95⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨104,-44⟩ ⟨-1,0⟩ 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,33⟩ 4))))
private theorem c_91 : checkTwoVarTree false (-802816) (638976) (16384) (16384) (622592) (-819200) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (622592) (-819200) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_89 t_92
private theorem c_93 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (589824) (-819200) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .splitY3 t_86 t_93
private theorem c_94 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (589824) (-851968) (65536) (65536) t_94 = true := combine_splitY3 (by decide) c_86 c_93
private def t_95 : TwoVarTree := .splitY2 t_79 t_94
private theorem c_95 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (589824) (-851968) (65536) (65536) t_95 = true := combine_splitY2 (by decide) c_79 c_94
private def t_96 : TwoVarTree := .splitX2 t_56 t_95
private theorem c_96 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (589824) (-851968) (65536) (65536) t_96 = true := combine_splitX2 (by decide) c_56 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))) .skip)) .skip)
private theorem c_97 : checkTwoVarTree false (-884736) (622592) (32768) (32768) (720896) (-851968) (65536) (65536) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,26⟩ ⟨0,0⟩ ⟨2,95⟩ 4) (.leaf ⟨80,-123⟩ ⟨0,0⟩ ⟨128,28⟩ 3))) (.splitY3 .skip (.splitX3 (.leaf ⟨144,-24⟩ ⟨0,0⟩ ⟨42,95⟩ 4) (.leaf ⟨64,-135⟩ ⟨0,0⟩ ⟨128,16⟩ 3)))) (.splitY3 .skip (.splitX3 (.leaf ⟨144,-20⟩ ⟨0,0⟩ ⟨38,95⟩ 4) .skip))) .skip))
private theorem c_98 : checkTwoVarTree false (-819200) (606208) (32768) (16384) (720896) (-851968) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨88,26⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,91⟩ 2))) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,91⟩ 2)))) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨80,-20⟩ ⟨0,0⟩ ⟨29,48⟩ 4) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨80,-16⟩ ⟨0,0⟩ ⟨25,48⟩ 4) (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨11,92⟩ 3))))) .skip))
private theorem c_99 : checkTwoVarTree false (-819200) (638976) (32768) (16384) (720896) (-851968) (65536) (65536) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree false (-819200) (622592) (32768) (32768) (720896) (-851968) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX2 t_97 t_100
private theorem c_101 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (720896) (-851968) (65536) (65536) t_101 = true := combine_splitX2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitX3 t_96 t_101
private theorem c_102 : checkTwoVarTree false (-851968) (622592) (65536) (32768) (655360) (-851968) (131072) (65536) t_102 = true := combine_splitX3 (by decide) c_96 c_101
private def t_103 : TwoVarTree := .splitY2 t_55 t_102
private theorem c_103 : checkTwoVarTree false (-851968) (589824) (65536) (65536) (655360) (-851968) (131072) (65536) t_103 = true := combine_splitY2 (by decide) c_55 c_102
private def t_104 : TwoVarTree := .splitX2 t_0 t_103
private theorem c_104 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (655360) (-851968) (131072) (65536) t_104 = true := combine_splitX2 (by decide) c_0 c_103
private def t_105 : TwoVarTree := .skip
private theorem c_105 : checkTwoVarTree false (-983040) (720896) (65536) (65536) (655360) (-851968) (131072) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .skip
private theorem c_106 : checkTwoVarTree false (-884736) (688128) (32768) (32768) (589824) (-851968) (65536) (65536) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree false (-835584) (671744) (16384) (16384) (557056) (-884736) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨-1,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨104,20⟩ ⟨-1,-1⟩ 2))) (.splitX3 (.leaf ⟨0,0⟩ ⟨120,-26⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨-1,0⟩ 3))))
private theorem c_108 : checkTwoVarTree false (-802816) (663552) (16384) (8192) (557056) (-884736) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)))
private theorem c_109 : checkTwoVarTree false (-802816) (679936) (16384) (8192) (557056) (-884736) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-802816) (671744) (16384) (16384) (557056) (-884736) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_107 t_110
private theorem c_111 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (557056) (-884736) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,16⟩ ⟨-1,-1⟩ 4) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨104,-10⟩ ⟨-1,0⟩ 4) .skip))))
private theorem c_112 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (622592) (-884736) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX3 t_111 t_112
private theorem c_113 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (589824) (-884736) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)))
private theorem c_114 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (557056) (-819200) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,61⟩ 8) (.leaf ⟨33,5⟩ ⟨0,0⟩ ⟨2,24⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨4,33⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨104,-36⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨96,20⟩ ⟨-1,-1⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨102,10⟩ ⟨-1,-1⟩ 3)))))
private theorem c_115 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (622592) (-819200) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX3 t_114 t_115
private theorem c_116 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (589824) (-819200) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitY3 t_113 t_116
private theorem c_117 : checkTwoVarTree false (-819200) (671744) (32768) (16384) (589824) (-851968) (65536) (65536) t_117 = true := combine_splitY3 (by decide) c_113 c_116
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) .skip)) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6) .skip))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨110,-28⟩ ⟨-1,0⟩ 4)) .skip))))
private theorem c_118 : checkTwoVarTree false (-819200) (704512) (32768) (16384) (589824) (-851968) (65536) (65536) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree false (-819200) (688128) (32768) (32768) (589824) (-851968) (65536) (65536) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitX2 t_106 t_119
private theorem c_120 : checkTwoVarTree false (-851968) (688128) (65536) (32768) (589824) (-851968) (65536) (65536) t_120 = true := combine_splitX2 (by decide) c_106 c_119
private def t_121 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨144,40⟩ ⟨0,0⟩ ⟨-2,97⟩ 4) (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨43,92⟩ 3))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨96,10⟩ ⟨-1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨120,26⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨30,93⟩ 2))))) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,1⟩ ⟨88,16⟩ ⟨-1,-1⟩ 4) .skip)) .skip))))
private theorem c_121 : checkTwoVarTree false (-851968) (688128) (65536) (32768) (720896) (-851968) (65536) (65536) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree false (-851968) (688128) (65536) (32768) (655360) (-851968) (131072) (65536) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .skip
private theorem c_123 : checkTwoVarTree false (-851968) (753664) (65536) (32768) (655360) (-851968) (131072) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (-851968) (720896) (65536) (65536) (655360) (-851968) (131072) (65536) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitX2 t_105 t_124
private theorem c_125 : checkTwoVarTree false (-917504) (720896) (131072) (65536) (655360) (-851968) (131072) (65536) t_125 = true := combine_splitX2 (by decide) c_105 c_124
private def t_126 : TwoVarTree := .splitY2 t_104 t_125
private theorem c_126 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (655360) (-851968) (131072) (65536) t_126 = true := combine_splitY2 (by decide) c_104 c_125

def s2_tree_69 : TwoVarTree := t_126
theorem s2_cert_69 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (655360) (-851968) (131072) (65536) s2_tree_69 = true := c_126

end DualSmale
