import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨168,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) .skip)) .skip)) .skip)) .skip)
private theorem c_0 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (327680) (-1015808) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨188,-12⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨186,14⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.leaf ⟨186,10⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (294912) (-950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨44,-2⟩ ⟨0,0⟩ ⟨-1,24⟩ 7) .skip)) .skip)
private theorem c_2 : checkTwoVarTree false (-720896) (557056) (65536) (32768) (360448) (-950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,40⟩ ⟨-1,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨122,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨-1,0⟩ 4)))) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨-1,0⟩ 4) .skip)) .skip)))
private theorem c_3 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (360448) (-966656) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨-6,73⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-2,69⟩ 4) .skip)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,11⟩ 2) (.splitY3 .skip (.leaf ⟨72,-2⟩ ⟨0,0⟩ ⟨-1,37⟩ 2))) (.splitX3 (.leaf ⟨23,0⟩ ⟨0,0⟩ ⟨-1,11⟩ 3) (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,35⟩ 6) (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨-1,35⟩ 6))))))
private theorem c_4 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (360448) (-933888) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-753664) (622592) (32768) (32768) (360448) (-950272) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨50,-5⟩ ⟨0,0⟩ ⟨0,24⟩ 4) .skip))
private theorem c_6 : checkTwoVarTree false (-688128) (622592) (32768) (32768) (360448) (-950272) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-720896) (622592) (65536) (32768) (360448) (-950272) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (360448) (-950272) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitX3 t_1 t_8
private theorem c_9 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (327680) (-950272) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .splitY3 t_0 t_9
private theorem c_10 : checkTwoVarTree false (-720896) (589824) (65536) (65536) (327680) (-983040) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree false (-589824) (589824) (65536) (65536) (327680) (-983040) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (327680) (-983040) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨168,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨170,6⟩ ⟨0,1⟩ ⟨0,0⟩ 3) .skip)))) (.splitX2 (.splitY2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,28⟩ ⟨-1,0⟩ 5) .skip))) .skip))
private theorem c_13 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (327680) (-1015808) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.leaf ⟨188,6⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_14 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (294912) (-950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,18⟩ ⟨-1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 6))
private theorem c_15 : checkTwoVarTree false (-770048) (671744) (16384) (16384) (360448) (-950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨108,16⟩ ⟨-1,0⟩ 4)) .skip) .skip) (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨-4,45⟩ 3) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨-1,0⟩ 4) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨124,-12⟩ ⟨-1,0⟩ 3)))) (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨112,14⟩ ⟨-1,0⟩ 3)) .skip)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_16 : checkTwoVarTree false (-737280) (671744) (16384) (16384) (360448) (-950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (360448) (-950272) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX3 t_14 t_17
private theorem c_18 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (327680) (-950272) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY3 t_13 t_18
private theorem c_19 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (327680) (-983040) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,16⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨160,14⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3)) (.splitY2 .skip (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,10⟩ ⟨-1,0⟩ 2) .skip) .skip)))))
private theorem c_20 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (327680) (-1015808) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_21 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (294912) (-950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_22 : checkTwoVarTree false (-770048) (704512) (16384) (16384) (360448) (-950272) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-2⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,0⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-12⟩ ⟨-1,0⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨106,-14⟩ ⟨-1,0⟩ 3)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨162,30⟩ ⟨-1,0⟩ 3) (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨-3,70⟩ 5)))
private theorem c_23 : checkTwoVarTree false (-737280) (696320) (16384) (8192) (360448) (-950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨124,-16⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,14⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-14⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨158,-20⟩ ⟨-1,0⟩ 7))
private theorem c_24 : checkTwoVarTree false (-737280) (712704) (16384) (8192) (360448) (-950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-737280) (704512) (16384) (16384) (360448) (-950272) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_22 t_25
private theorem c_26 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (360448) (-950272) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (327680) (-950272) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY3 t_20 t_27
private theorem c_28 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (327680) (-983040) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitY2 t_19 t_28
private theorem c_29 : checkTwoVarTree false (-753664) (688128) (32768) (32768) (327680) (-983040) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_19 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨164,32⟩ ⟨0,1⟩ ⟨0,0⟩ 3) .skip)) .skip)) .skip)
private theorem c_30 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (327680) (-1015808) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.leaf ⟨196,56⟩ ⟨0,1⟩ ⟨0,0⟩ 4)
private theorem c_31 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (294912) (-950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,68⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨104,-2⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨110,-8⟩ ⟨-1,0⟩ 3)) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨108,-2⟩ ⟨-1,0⟩ 3))))) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨104,-8⟩ ⟨-1,0⟩ 3))) .skip)) .skip)))
private theorem c_32 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (360448) (-966656) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨-4,45⟩ 3) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨94,-8⟩ ⟨0,0⟩ ⟨-1,45⟩ 2)) .skip) (.splitX2 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨-3,71⟩ 5) (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨-1,43⟩ 4))))
private theorem c_33 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (360448) (-933888) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (360448) (-950272) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (327680) (-950272) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitY3 t_30 t_35
private theorem c_36 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (327680) (-983040) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitX2 t_29 t_36
private theorem c_37 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (327680) (-983040) (65536) (65536) t_37 = true := combine_splitX2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5)))
private theorem c_38 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (327680) (-1015808) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,66⟩ ⟨-1,0⟩ 6) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨122,-10⟩ ⟨-1,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨160,32⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨152,8⟩ ⟨-1,0⟩ 8))))
private theorem c_39 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (327680) (-950272) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (327680) (-983040) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7)
private theorem c_41 : checkTwoVarTree false (-753664) (770048) (32768) (16384) (327680) (-983040) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-753664) (753664) (32768) (32768) (327680) (-983040) (65536) (65536) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨184,14⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.splitY3 .skip (.leaf ⟨168,32⟩ ⟨0,1⟩ ⟨0,0⟩ 2))) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨176,48⟩ ⟨0,1⟩ ⟨0,0⟩ 2)))) (.splitY3 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨-1,0⟩ 2) .skip) .skip)) .skip)))
private theorem c_43 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (327680) (-1015808) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.leaf ⟨196,-36⟩ ⟨1,1⟩ ⟨0,0⟩ 3)
private theorem c_44 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (294912) (-950272) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,22⟩ ⟨-1,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨112,10⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨108,4⟩ ⟨-1,0⟩ 7))) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-8⟩ ⟨-1,0⟩ 4) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨104,-4⟩ ⟨-1,0⟩ 5))))) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3))
private theorem c_45 : checkTwoVarTree false (-704512) (729088) (16384) (8192) (360448) (-950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨118,-6⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨108,10⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,0⟩ 4)))) (.splitX3 (.leaf ⟨0,1⟩ ⟨144,-36⟩ ⟨-1,0⟩ 3) (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨-2,43⟩ 4)))
private theorem c_46 : checkTwoVarTree false (-704512) (745472) (16384) (8192) (360448) (-950272) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-704512) (737280) (16384) (16384) (360448) (-950272) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,69⟩ 3)) .skip) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨116,-4⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,70⟩ 3)))) (.splitX2 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨18,-2⟩ ⟨0,0⟩ ⟨0,11⟩ 3))) .skip)) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2)))
private theorem c_48 : checkTwoVarTree false (-671744) (737280) (16384) (16384) (360448) (-950272) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (360448) (-950272) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX3 t_44 t_49
private theorem c_50 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (327680) (-950272) (65536) (32768) t_50 = true := combine_splitX3 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .splitY3 t_43 t_50
private theorem c_51 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (327680) (-983040) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_43 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨152,24⟩ ⟨-1,0⟩ 5)) (.splitY2 (.splitY3 .skip (.leaf ⟨174,48⟩ ⟨0,1⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_52 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (294912) (-1015808) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨134,8⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨120,18⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,8⟩ ⟨-1,0⟩ 2) .skip))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,6⟩ ⟨-1,0⟩ 3) .skip) .skip))))
private theorem c_53 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (360448) (-1015808) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (327680) (-1015808) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 5)
private theorem c_55 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (294912) (-950272) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,16⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,20⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨120,-4⟩ ⟨-1,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨144,-24⟩ ⟨-1,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2)))
private theorem c_56 : checkTwoVarTree false (-704512) (770048) (16384) (16384) (360448) (-950272) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨110,-36⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 6)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 4)) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 2))
private theorem c_57 : checkTwoVarTree false (-671744) (761856) (16384) (8192) (360448) (-950272) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 5) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 4)) (.splitX3 (.leaf ⟨0,1⟩ ⟨116,-56⟩ ⟨-1,0⟩ 3) (.leaf ⟨96,-8⟩ ⟨0,0⟩ ⟨-2,43⟩ 3)))
private theorem c_58 : checkTwoVarTree false (-671744) (778240) (16384) (8192) (360448) (-950272) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-671744) (770048) (16384) (16384) (360448) (-950272) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_56 t_59
private theorem c_60 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (360448) (-950272) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitX3 t_55 t_60
private theorem c_61 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (327680) (-950272) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_55 c_60
private def t_62 : TwoVarTree := .splitY3 t_54 t_61
private theorem c_62 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (327680) (-983040) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_54 c_61
private def t_63 : TwoVarTree := .splitY2 t_51 t_62
private theorem c_63 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (327680) (-983040) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_51 c_62
private def t_64 : TwoVarTree := .splitX2 t_42 t_63
private theorem c_64 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (327680) (-983040) (65536) (65536) t_64 = true := combine_splitX2 (by decide) c_42 c_63
private def t_65 : TwoVarTree := .splitY2 t_37 t_64
private theorem c_65 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (327680) (-983040) (65536) (65536) t_65 = true := combine_splitY2 (by decide) c_37 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨160,-12⟩ ⟨1,1⟩ ⟨0,0⟩ 5) .skip))) .skip)) .skip)
private theorem c_66 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (327680) (-1015808) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-4,27⟩ 2)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨186,-2⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨212,8⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨208,8⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨108,16⟩ ⟨0,0⟩ ⟨-4,27⟩ 3))))
private theorem c_67 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (294912) (-950272) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨-3,46⟩ 3) .skip)) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨156,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,16⟩ 4) .skip))) (.leaf ⟨208,16⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.splitX3 (.leaf ⟨136,-4⟩ ⟨0,0⟩ ⟨-3,47⟩ 3) .skip))))
private theorem c_68 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (360448) (-950272) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (327680) (-950272) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY3 t_66 t_69
private theorem c_70 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (327680) (-983040) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX2 t_65 t_70
private theorem c_71 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (327680) (-983040) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_65 c_70
private def t_72 : TwoVarTree := .splitY2 t_12 t_71
private theorem c_72 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (327680) (-983040) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_12 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (458752) (-1015808) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨94,24⟩ ⟨-1,0⟩ 4)) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,2⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,65⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,65⟩ 5)) (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,35⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨102,-4⟩ ⟨-1,-1⟩ 5) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,12⟩ ⟨-1,0⟩ 4) .skip)) .skip)))) .skip)) .skip) .skip)
private theorem c_74 : checkTwoVarTree false (-655360) (589824) (131072) (65536) (458752) (-950272) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,4⟩ ⟨-1,0⟩ 3) .skip) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,65⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,18⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨104,14⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨104,12⟩ ⟨-1,0⟩ 4)))))
private theorem c_75 : checkTwoVarTree false (-770048) (663552) (16384) (8192) (425984) (-950272) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨0,23⟩ 7) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,10⟩ ⟨-1,0⟩ 2) .skip)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨126,2⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,14⟩ ⟨-1,0⟩ 4))))
private theorem c_76 : checkTwoVarTree false (-770048) (679936) (16384) (8192) (425984) (-950272) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-770048) (671744) (16384) (16384) (425984) (-950272) (32768) (32768) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,66⟩ 5) .skip) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨118,-6⟩ ⟨-1,0⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,66⟩ 8)) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨108,-10⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨102,-30⟩ ⟨-1,0⟩ 5)) .skip))))
private theorem c_78 : checkTwoVarTree false (-737280) (671744) (16384) (16384) (425984) (-950272) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (425984) (-950272) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,32⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 8))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4))
private theorem c_80 : checkTwoVarTree false (-770048) (704512) (16384) (16384) (425984) (-950272) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-32⟩ ⟨-1,0⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-32⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨96,-48⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨104,-36⟩ ⟨-1,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-44⟩ ⟨-1,0⟩ 4) (.splitY2 (.leaf ⟨-1,1⟩ ⟨102,0⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,4⟩ ⟨-1,-1⟩ 3)))))
private theorem c_81 : checkTwoVarTree false (-737280) (696320) (16384) (8192) (425984) (-950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-40⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨102,-16⟩ ⟨-1,0⟩ 4)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,23⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,10⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-24⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨110,8⟩ ⟨-1,-1⟩ 3))))
private theorem c_82 : checkTwoVarTree false (-737280) (712704) (16384) (8192) (425984) (-950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree false (-737280) (704512) (16384) (16384) (425984) (-950272) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX2 t_80 t_83
private theorem c_84 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (425984) (-950272) (32768) (32768) t_84 = true := combine_splitX2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitY2 t_79 t_84
private theorem c_85 : checkTwoVarTree false (-753664) (688128) (32768) (32768) (425984) (-950272) (32768) (32768) t_85 = true := combine_splitY2 (by decide) c_79 c_84
private def t_86 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨1,71⟩ 2)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,8⟩ ⟨-1,-1⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨108,12⟩ ⟨-1,-1⟩ 3)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨96,10⟩ ⟨-1,0⟩ 6))))) .skip)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨5,66⟩ 4)) .skip))))
private theorem c_86 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (425984) (-950272) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (425984) (-950272) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY3 .skip (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,12⟩ ⟨-1,0⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,20⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨104,8⟩ ⟨-1,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,91⟩ 3))) .skip))
private theorem c_88 : checkTwoVarTree false (-753664) (671744) (32768) (16384) (491520) (-950272) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨116,2⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,91⟩ 4))) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))))
private theorem c_89 : checkTwoVarTree false (-770048) (704512) (16384) (16384) (491520) (-950272) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,8⟩ ⟨-1,-1⟩ 3) .skip) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-30⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨100,8⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨4,23⟩ 4))))
private theorem c_90 : checkTwoVarTree false (-737280) (704512) (16384) (16384) (491520) (-950272) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree false (-753664) (704512) (32768) (16384) (491520) (-950272) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_88 t_91
private theorem c_92 : checkTwoVarTree false (-753664) (688128) (32768) (32768) (491520) (-950272) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_88 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree false (-688128) (688128) (32768) (32768) (491520) (-950272) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (491520) (-950272) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_87 t_94
private theorem c_95 : checkTwoVarTree false (-720896) (688128) (65536) (32768) (458752) (-950272) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_87 c_94
private def t_96 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4)
private theorem c_96 : checkTwoVarTree false (-770048) (737280) (16384) (16384) (425984) (-950272) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨-1,0⟩ 3)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,23⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,12⟩ ⟨-1,0⟩ 7) (.splitX2 (.leaf ⟨0,0⟩ ⟨124,-28⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨108,-20⟩ ⟨-1,0⟩ 3))))
private theorem c_97 : checkTwoVarTree false (-737280) (729088) (16384) (8192) (425984) (-950272) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨126,-22⟩ ⟨-1,0⟩ 4)))
private theorem c_98 : checkTwoVarTree false (-737280) (745472) (16384) (8192) (425984) (-950272) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (-737280) (737280) (16384) (16384) (425984) (-950272) (32768) (32768) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_96 t_99
private theorem c_100 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (425984) (-950272) (32768) (32768) t_100 = true := combine_splitX2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 3) .skip) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-34⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨106,14⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨4,23⟩ 5))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨-1,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,93⟩ 5)))))
private theorem c_101 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (491520) (-950272) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree false (-753664) (737280) (32768) (16384) (458752) (-950272) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7) (.splitX2 .skip (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 6)) .skip)))
private theorem c_103 : checkTwoVarTree false (-753664) (770048) (32768) (16384) (458752) (-950272) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree false (-753664) (753664) (32768) (32768) (458752) (-950272) (65536) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-18⟩ ⟨-1,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨108,6⟩ ⟨-1,-1⟩ 5)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,10⟩ ⟨-1,-1⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨1,16⟩ 5))))
private theorem c_105 : checkTwoVarTree false (-704512) (729088) (16384) (8192) (425984) (-950272) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨110,-8⟩ ⟨-1,0⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨104,-2⟩ ⟨-1,0⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,93⟩ 4))
private theorem c_106 : checkTwoVarTree false (-704512) (745472) (16384) (8192) (425984) (-966656) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-12⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨104,4⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨112,14⟩ ⟨-1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-1,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,-26⟩ ⟨-1,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,10⟩ ⟨-1,-1⟩ 4)))
private theorem c_107 : checkTwoVarTree false (-704512) (745472) (16384) (8192) (425984) (-933888) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY3 t_106 t_107
private theorem c_108 : checkTwoVarTree false (-704512) (745472) (16384) (8192) (425984) (-950272) (32768) (32768) t_108 = true := combine_splitY3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitY2 t_105 t_108
private theorem c_109 : checkTwoVarTree false (-704512) (737280) (16384) (16384) (425984) (-950272) (32768) (32768) t_109 = true := combine_splitY2 (by decide) c_105 c_108
private def t_110 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.splitY3 .skip (.leaf ⟨92,-2⟩ ⟨0,0⟩ ⟨1,43⟩ 2)) (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4) (.splitY3 .skip (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨1,43⟩ 2)))) (.splitY3 .skip (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨5,67⟩ 4))))
private theorem c_110 : checkTwoVarTree false (-671744) (737280) (16384) (16384) (425984) (-950272) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (425984) (-950272) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,1⟩ ⟨96,12⟩ ⟨-1,-1⟩ 2)) .skip) (.splitX2 (.leaf ⟨-1,1⟩ ⟨102,16⟩ ⟨-1,-1⟩ 2) (.splitY2 .skip (.leaf ⟨-1,1⟩ ⟨98,16⟩ ⟨-1,-1⟩ 3)))) .skip) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨126,30⟩ ⟨-1,-1⟩ 5) .skip)) .skip)))
private theorem c_112 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (491520) (-950272) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX3 t_111 t_112
private theorem c_113 : checkTwoVarTree false (-688128) (737280) (32768) (16384) (458752) (-950272) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,8⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-10⟩ ⟨-1,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,93⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨124,-16⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨120,-18⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,14⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨104,-36⟩ ⟨-1,0⟩ 6))))
private theorem c_114 : checkTwoVarTree false (-704512) (761856) (16384) (8192) (425984) (-950272) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨120,-6⟩ ⟨0,0⟩ ⟨-1,94⟩ 7)) (.splitX3 (.leaf ⟨0,1⟩ ⟨128,-16⟩ ⟨-1,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-48⟩ ⟨-1,0⟩ 3))))
private theorem c_115 : checkTwoVarTree false (-704512) (778240) (16384) (8192) (425984) (-950272) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree false (-704512) (770048) (16384) (16384) (425984) (-950272) (32768) (32768) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,1⟩ ⟨110,4⟩ ⟨-1,-1⟩ 3)) .skip) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨104,2⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨-1,-1⟩ 3)) (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,67⟩ 3)))))
private theorem c_117 : checkTwoVarTree false (-671744) (761856) (16384) (8192) (425984) (-950272) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨96,-48⟩ ⟨-1,0⟩ 4) (.splitY2 .skip (.leaf ⟨-2,1⟩ ⟨128,8⟩ ⟨-1,-1⟩ 4))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,2⟩ ⟨-1,-1⟩ 3) .skip)) (.splitX3 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,10⟩ ⟨-1,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4))))
private theorem c_118 : checkTwoVarTree false (-671744) (778240) (16384) (8192) (425984) (-950272) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree false (-671744) (770048) (16384) (16384) (425984) (-950272) (32768) (32768) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitX2 t_116 t_119
private theorem c_120 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (425984) (-950272) (32768) (32768) t_120 = true := combine_splitX2 (by decide) c_116 c_119
private def t_121 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-12⟩ ⟨-1,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨106,22⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨64,-6⟩ ⟨0,0⟩ ⟨8,47⟩ 6))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,-8⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨100,-46⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,-14⟩ ⟨0,0⟩ ⟨15,94⟩ 7)))) (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,63⟩ 4) (.splitY3 .skip (.leaf ⟨144,-14⟩ ⟨0,0⟩ ⟨16,95⟩ 3)))))
private theorem c_121 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (491520) (-950272) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree false (-688128) (770048) (32768) (16384) (458752) (-950272) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitY2 t_113 t_122
private theorem c_123 : checkTwoVarTree false (-688128) (753664) (32768) (32768) (458752) (-950272) (65536) (32768) t_123 = true := combine_splitY2 (by decide) c_113 c_122
private def t_124 : TwoVarTree := .splitX2 t_104 t_123
private theorem c_124 : checkTwoVarTree false (-720896) (753664) (65536) (32768) (458752) (-950272) (65536) (32768) t_124 = true := combine_splitX2 (by decide) c_104 c_123
private def t_125 : TwoVarTree := .splitY2 t_95 t_124
private theorem c_125 : checkTwoVarTree false (-720896) (720896) (65536) (65536) (458752) (-950272) (65536) (32768) t_125 = true := combine_splitY2 (by decide) c_95 c_124
private def t_126 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨188,14⟩ ⟨1,1⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨170,16⟩ ⟨1,1⟩ ⟨0,0⟩ 6)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨160,16⟩ ⟨1,1⟩ ⟨0,0⟩ 3)) .skip)))) .skip)) .skip)
private theorem c_126 : checkTwoVarTree false (-589824) (720896) (65536) (65536) (458752) (-950272) (65536) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX2 t_125 t_126
private theorem c_127 : checkTwoVarTree false (-655360) (720896) (131072) (65536) (458752) (-950272) (65536) (32768) t_127 = true := combine_splitX2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitY2 t_74 t_127
private theorem c_128 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (458752) (-950272) (65536) (32768) t_128 = true := combine_splitY2 (by decide) c_74 c_127
private def t_129 : TwoVarTree := .splitY3 t_73 t_128
private theorem c_129 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (458752) (-983040) (65536) (65536) t_129 = true := combine_splitY3 (by decide) c_73 c_128
private def t_130 : TwoVarTree := .splitX3 t_72 t_129
private theorem c_130 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (393216) (-983040) (131072) (65536) t_130 = true := combine_splitX3 (by decide) c_72 c_129

def s2_tree_64 : TwoVarTree := t_130
theorem s2_cert_64 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (393216) (-983040) (131072) (65536) s2_tree_64 = true := c_130

end DualSmale
