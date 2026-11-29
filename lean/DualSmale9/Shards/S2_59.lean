import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨168,-44⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 7))
private theorem c_0 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (294912) (-1015808) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨132,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨110,-16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,-16⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,-20⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-20⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨116,-12⟩ ⟨0,0⟩ 2)))))
private theorem c_1 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (294912) (-1015808) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (294912) (-1015808) (32768) (32768) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-16⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-24⟩ ⟨0,0⟩ 2) .skip) .skip))))
private theorem c_3 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (360448) (-1015808) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (327680) (-1015808) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨126,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨140,-16⟩ ⟨0,0⟩ 4)))
private theorem c_5 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (294912) (-950272) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_6 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (360448) (-950272) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨118,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨120,48⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_7 : checkTwoVarTree false (-868352) (532480) (16384) (8192) (360448) (-950272) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-20⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-20⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨130,6⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_8 : checkTwoVarTree false (-868352) (548864) (16384) (8192) (360448) (-950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (360448) (-950272) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (360448) (-950272) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitX3 t_5 t_10
private theorem c_11 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (327680) (-950272) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY3 t_4 t_11
private theorem c_12 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (327680) (-983040) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨142,-16⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_13 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (327680) (-1015808) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_14 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (294912) (-950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_15 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (360448) (-950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (327680) (-950272) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (327680) (-983040) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitY2 t_12 t_17
private theorem c_18 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (327680) (-983040) (65536) (65536) t_18 = true := combine_splitY2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 (.splitY2 (.splitY3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) .skip)) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨160,-8⟩ ⟨-1,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨106,-34⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨116,16⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨122,28⟩ ⟨0,0⟩ 3)))) .skip)) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,-2⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,-32⟩ ⟨0,0⟩ 2) .skip)) .skip))))) (.splitY3 .skip (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨5,-128⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip))) .skip)))
private theorem c_19 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (327680) (-1015808) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨168,-48⟩ ⟨0,1⟩ ⟨-4,12⟩ 2) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨124,48⟩ ⟨0,0⟩ 8) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨100,-4⟩ ⟨0,0⟩ 3))))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-6,45⟩ 2))) (.leaf ⟨164,-66⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)))
private theorem c_20 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (294912) (-950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨106,-36⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨112,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨120,24⟩ ⟨0,0⟩ 3)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_21 : checkTwoVarTree false (-835584) (565248) (16384) (8192) (294912) (-950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨132,-28⟩ ⟨-1,1⟩ 6))) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_22 : checkTwoVarTree false (-835584) (581632) (16384) (8192) (294912) (-950272) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-835584) (573440) (16384) (16384) (294912) (-950272) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.leaf ⟨178,-56⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,26⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,23⟩ 2)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨110,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,23⟩ 3))))
private theorem c_24 : checkTwoVarTree false (-802816) (573440) (16384) (16384) (294912) (-950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (294912) (-950272) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_20 t_25
private theorem c_26 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (294912) (-950272) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_20 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨126,48⟩ ⟨0,0⟩ 2))) .skip) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,-1⟩ ⟨122,16⟩ ⟨0,0⟩ 4)) .skip)) .skip)
private theorem c_27 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (344064) (-966656) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨124,14⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨112,4⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,-6⟩ ⟨-1,1⟩ 3)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,16⟩ ⟨-1,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨104,18⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨126,-40⟩ ⟨-1,1⟩ 4)))) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)))
private theorem c_28 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (344064) (-966656) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (344064) (-966656) (16384) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨120,16⟩ ⟨0,0⟩ 3))) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨116,16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨122,-16⟩ ⟨-1,1⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,8⟩ ⟨-1,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨124,-48⟩ ⟨-1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨120,-54⟩ ⟨-1,1⟩ 4)))) .skip))
private theorem c_30 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (376832) (-966656) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (360448) (-966656) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,36⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-2,67⟩ 4)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,34⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3))))
private theorem c_32 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (360448) (-933888) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (360448) (-950272) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX3 t_26 t_33
private theorem c_34 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (327680) (-950272) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_26 c_33
private def t_35 : TwoVarTree := .splitY3 t_19 t_34
private theorem c_35 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (327680) (-983040) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_19 c_34
private def t_36 : TwoVarTree := .splitX2 t_18 t_35
private theorem c_36 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (327680) (-983040) (65536) (65536) t_36 = true := combine_splitX2 (by decide) c_18 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (458752) (-1015808) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_38 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (425984) (-950272) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨106,-16⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨118,50⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨126,48⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨-1,-1⟩ ⟨108,40⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,-1⟩ ⟨112,16⟩ ⟨0,0⟩ 3)))))
private theorem c_39 : checkTwoVarTree false (-868352) (532480) (16384) (8192) (425984) (-950272) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨116,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨126,50⟩ ⟨0,0⟩ 3)) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,16⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨132,22⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨118,50⟩ ⟨0,0⟩ 3))))
private theorem c_40 : checkTwoVarTree false (-868352) (548864) (16384) (8192) (425984) (-950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (425984) (-950272) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_38 t_41
private theorem c_42 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (425984) (-950272) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨120,48⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,20⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨120,-32⟩ ⟨-1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,20⟩ ⟨-1,0⟩ 3) .skip)))))
private theorem c_43 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (491520) (-950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (458752) (-950272) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_37 t_44
private theorem c_45 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (458752) (-983040) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_37 c_44
private def t_46 : TwoVarTree := .skip
private theorem c_46 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (458752) (-1015808) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) .skip)
private theorem c_47 : checkTwoVarTree false (-901120) (573440) (16384) (16384) (425984) (-950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨106,-28⟩ ⟨0,0⟩ 2)) (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,16⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨112,36⟩ ⟨-1,0⟩ 5))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))
private theorem c_48 : checkTwoVarTree false (-868352) (573440) (16384) (16384) (425984) (-950272) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (425984) (-950272) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3)) .skip) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)))
private theorem c_50 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (491520) (-950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (458752) (-950272) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY3 t_46 t_51
private theorem c_52 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (458752) (-983040) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_46 c_51
private def t_53 : TwoVarTree := .splitY2 t_45 t_52
private theorem c_53 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (458752) (-983040) (65536) (65536) t_53 = true := combine_splitY2 (by decide) c_45 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (458752) (-1015808) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨-1,0⟩ 3) .skip)) .skip)) .skip)
private theorem c_55 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (425984) (-966656) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨112,14⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨94,-2⟩ ⟨0,0⟩ 2))) .skip) (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨112,12⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,-1⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,34⟩ 2)))) .skip)
private theorem c_56 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (409600) (-933888) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨98,32⟩ ⟨-1,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨100,32⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,-24⟩ ⟨-1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨126,8⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨108,8⟩ ⟨-1,0⟩ 4))) (.splitY2 (.splitY3 .skip (.leaf ⟨50,-6⟩ ⟨0,0⟩ ⟨1,34⟩ 3)) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,-2⟩ ⟨-1,1⟩ 2)) (.leaf ⟨0,0⟩ ⟨120,-50⟩ ⟨-1,1⟩ 4)) .skip)))
private theorem c_57 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (409600) (-933888) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (409600) (-933888) (16384) (16384) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨62,-1⟩ ⟨0,0⟩ ⟨2,48⟩ 8)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨-1,1⟩ 5) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨104,8⟩ ⟨-1,0⟩ 3)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-48⟩ ⟨-1,1⟩ 6))) .skip))
private theorem c_59 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (442368) (-933888) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (425984) (-933888) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY3 t_55 t_60
private theorem c_61 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (425984) (-950272) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_55 c_60
private def t_62 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨-1,1⟩ 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨116,4⟩ ⟨-1,0⟩ 3) .skip)) .skip)) .skip))
private theorem c_62 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (491520) (-950272) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (458752) (-950272) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_54 t_63
private theorem c_64 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (458752) (-983040) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_54 c_63
private def t_65 : TwoVarTree := .splitX2 t_53 t_64
private theorem c_65 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (458752) (-983040) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_53 c_64
private def t_66 : TwoVarTree := .splitX3 t_36 t_65
private theorem c_66 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (393216) (-983040) (131072) (65536) t_66 = true := combine_splitX3 (by decide) c_36 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_67 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (327680) (-851968) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨116,16⟩ ⟨-1,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)))
private theorem c_68 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (425984) (-884736) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3))
private theorem c_69 : checkTwoVarTree false (-901120) (540672) (16384) (16384) (491520) (-884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨108,16⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨122,-32⟩ ⟨-1,1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-24⟩ ⟨-1,1⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨108,-36⟩ ⟨-1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,1⟩ 3)))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 7))
private theorem c_70 : checkTwoVarTree false (-868352) (532480) (16384) (8192) (491520) (-884736) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨112,32⟩ ⟨-1,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨116,16⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨-1,1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))
private theorem c_71 : checkTwoVarTree false (-868352) (548864) (16384) (8192) (491520) (-884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree false (-868352) (540672) (16384) (16384) (491520) (-884736) (32768) (32768) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (491520) (-884736) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitX3 t_68 t_73
private theorem c_74 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (458752) (-884736) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_68 c_73
private def t_75 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_75 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (458752) (-819200) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree false (-884736) (540672) (32768) (16384) (458752) (-851968) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3) .skip) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_77 : checkTwoVarTree false (-884736) (573440) (32768) (16384) (458752) (-851968) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-884736) (557056) (32768) (32768) (458752) (-851968) (65536) (65536) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,73⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,34⟩ 3)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,12⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,74⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨6,69⟩ 4)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,12⟩ 6)))
private theorem c_79 : checkTwoVarTree false (-835584) (540672) (16384) (16384) (425984) (-884736) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨142,-2⟩ ⟨0,0⟩ ⟨3,74⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,69⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_80 : checkTwoVarTree false (-802816) (540672) (16384) (16384) (425984) (-884736) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (425984) (-884736) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,67⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-20⟩ ⟨-1,1⟩ 5) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨124,-24⟩ ⟨-1,1⟩ 3)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨136,-14⟩ ⟨-1,1⟩ 3))))) .skip) (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨110,-24⟩ ⟨-1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨120,-24⟩ ⟨-1,1⟩ 3)) .skip)) .skip))
private theorem c_82 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (491520) (-901120) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,44⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,67⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,34⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨96,32⟩ ⟨-1,0⟩ 4)))) (.splitX3 (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨7,44⟩ 3) (.splitY3 .skip (.leaf ⟨17,-1⟩ ⟨0,0⟩ ⟨2,9⟩ 2))))
private theorem c_83 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (491520) (-868352) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (491520) (-884736) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX3 t_81 t_84
private theorem c_85 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (458752) (-884736) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_81 c_84
private def t_86 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,15⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_86 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (458752) (-819200) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree false (-819200) (540672) (32768) (16384) (458752) (-851968) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨6,69⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨152,20⟩ ⟨-1,0⟩ 5))
private theorem c_88 : checkTwoVarTree false (-835584) (573440) (16384) (16384) (425984) (-884736) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨120,-4⟩ ⟨0,0⟩ ⟨2,61⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨6,69⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨2,45⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨6,69⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)))
private theorem c_89 : checkTwoVarTree false (-802816) (573440) (16384) (16384) (425984) (-884736) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (425984) (-884736) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨106,44⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-8⟩ ⟨-1,1⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨98,36⟩ ⟨-1,0⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,22⟩ ⟨-1,0⟩ 4)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5)))
private theorem c_91 : checkTwoVarTree false (-835584) (565248) (16384) (8192) (491520) (-884736) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,-56⟩ ⟨-1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨132,-16⟩ ⟨-1,1⟩ 3)))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3))
private theorem c_92 : checkTwoVarTree false (-835584) (581632) (16384) (8192) (491520) (-884736) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree false (-835584) (573440) (16384) (16384) (491520) (-884736) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨-1,0⟩ 3))) .skip) .skip) (.splitX3 (.leaf ⟨94,-2⟩ ⟨0,0⟩ ⟨7,44⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-8⟩ ⟨-1,0⟩ 4) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨72,-1⟩ ⟨0,0⟩ ⟨8,36⟩ 2))))))
private theorem c_94 : checkTwoVarTree false (-802816) (565248) (16384) (8192) (491520) (-884736) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-52⟩ ⟨-1,1⟩ 8) .skip) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,44⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨130,-20⟩ ⟨-1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨112,12⟩ ⟨-1,0⟩ 2)) (.leaf ⟨-1,1⟩ ⟨104,12⟩ ⟨-1,-1⟩ 3))))
private theorem c_95 : checkTwoVarTree false (-802816) (581632) (16384) (8192) (491520) (-884736) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree false (-802816) (573440) (16384) (16384) (491520) (-884736) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX2 t_93 t_96
private theorem c_97 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (491520) (-884736) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_93 c_96
private def t_98 : TwoVarTree := .splitX3 t_90 t_97
private theorem c_98 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (458752) (-884736) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_90 c_97
private def t_99 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_99 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (458752) (-819200) (65536) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree false (-819200) (573440) (32768) (16384) (458752) (-851968) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY2 t_87 t_100
private theorem c_101 : checkTwoVarTree false (-819200) (557056) (32768) (32768) (458752) (-851968) (65536) (65536) t_101 = true := combine_splitY2 (by decide) c_87 c_100
private def t_102 : TwoVarTree := .splitX2 t_78 t_101
private theorem c_102 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (458752) (-851968) (65536) (65536) t_102 = true := combine_splitX2 (by decide) c_78 c_101
private def t_103 : TwoVarTree := .splitX3 t_67 t_102
private theorem c_103 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (393216) (-851968) (131072) (65536) t_103 = true := combine_splitX3 (by decide) c_67 c_102
private def t_104 : TwoVarTree := .splitY3 t_66 t_103
private theorem c_104 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (393216) (-917504) (131072) (131072) t_104 = true := combine_splitY3 (by decide) c_66 c_103

def s2_tree_59 : TwoVarTree := t_104
theorem s2_cert_59 : checkTwoVarTree false (-851968) (557056) (65536) (32768) (393216) (-917504) (131072) (131072) s2_tree_59 = true := c_104

end DualSmale
