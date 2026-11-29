import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_0 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (589824) (-720896) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (557056) (-753664) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨144,-24⟩ ⟨0,0⟩ ⟨48,103⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨136,16⟩ ⟨0,0⟩ ⟨12,103⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_2 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (622592) (-753664) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨16,35⟩ 3) (.leaf ⟨144,-16⟩ ⟨0,0⟩ ⟨37,103⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,43⟩ 3))
private theorem c_3 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (622592) (-753664) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (622592) (-753664) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (589824) (-753664) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_6 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (589824) (-688128) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (589824) (-720896) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,27⟩ 3)
private theorem c_8 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (557056) (-753664) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_9 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (622592) (-753664) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨64,-8⟩ ⟨0,0⟩ ⟨16,35⟩ 3) (.leaf ⟨144,12⟩ ⟨0,0⟩ ⟨17,104⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,43⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨68,-2⟩ ⟨0,0⟩ ⟨16,35⟩ 2) (.leaf ⟨120,12⟩ ⟨0,0⟩ ⟨13,84⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,43⟩ 3)))
private theorem c_10 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (622592) (-753664) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (622592) (-753664) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_8 t_11
private theorem c_12 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (589824) (-753664) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (589824) (-688128) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (589824) (-720896) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_7 t_14
private theorem c_15 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (589824) (-720896) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_7 c_14
private def t_16 : TwoVarTree := .splitX2 t_0 t_15
private theorem c_16 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (589824) (-720896) (65536) (65536) t_16 = true := combine_splitX2 (by decide) c_0 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_17 : checkTwoVarTree false (-1015808) (344064) (32768) (16384) (589824) (-720896) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_18 : checkTwoVarTree false (-1015808) (376832) (32768) (16384) (589824) (-720896) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (589824) (-720896) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_20 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (557056) (-753664) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨16,35⟩ 3) (.leaf ⟨100,12⟩ ⟨0,0⟩ ⟨11,69⟩ 4)) (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨104,10⟩ ⟨0,0⟩ ⟨13,69⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_21 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (622592) (-753664) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (589824) (-753664) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_23 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (589824) (-688128) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (589824) (-720896) (65536) (65536) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,69⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_25 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (589824) (-720896) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (589824) (-720896) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_19 t_26
private theorem c_27 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (589824) (-720896) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_19 c_26
private def t_28 : TwoVarTree := .splitY2 t_16 t_27
private theorem c_28 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (589824) (-720896) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_16 c_27
private def t_29 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨12,3⟩ ⟨0,0⟩ ⟨1,7⟩ 4) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,43⟩ 4)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨120,12⟩ ⟨0,0⟩ ⟨19,59⟩ 3) (.leaf ⟨108,10⟩ ⟨0,0⟩ ⟨14,69⟩ 7)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,43⟩ 5)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_29 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (589824) (-720896) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (589824) (-720896) (65536) (65536) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨92,-12⟩ ⟨0,-1⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,-36⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨100,28⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_31 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (688128) (-753664) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,-32⟩ ⟨0,0⟩ 8) .skip) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,-40⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨128,-32⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,1⟩ ⟨98,2⟩ ⟨0,-1⟩ 4)))
private theorem c_32 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (753664) (-753664) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (720896) (-753664) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨128,-44⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_34 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (720896) (-688128) (65536) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (720896) (-720896) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_36 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (720896) (-753664) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_37 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (720896) (-688128) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (720896) (-720896) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_35 t_38
private theorem c_39 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (720896) (-720896) (65536) (65536) t_39 = true := combine_splitY2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨43,-120⟩ ⟨0,0⟩ ⟨128,10⟩ 7) (.leaf ⟨112,6⟩ ⟨0,0⟩ ⟨26,97⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,61⟩ 4))
private theorem c_40 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (688128) (-770048) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨33,104⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨110,-28⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨72,18⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨64,30⟩ ⟨0,0⟩ 5)))) (.splitX3 (.leaf ⟨-1,1⟩ ⟨136,-32⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,-26⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨72,14⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨108,-16⟩ ⟨0,0⟩ 4)))))
private theorem c_41 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (688128) (-737280) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.leaf ⟨104,-20⟩ ⟨0,0⟩ ⟨37,68⟩ 4) .skip)
private theorem c_42 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (688128) (-737280) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (688128) (-737280) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY3 t_40 t_43
private theorem c_44 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (688128) (-753664) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨112,6⟩ ⟨0,0⟩ ⟨43,117⟩ 6) .skip))
private theorem c_45 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (753664) (-753664) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (720896) (-753664) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨112,-20⟩ ⟨0,0⟩ ⟨43,68⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_47 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (688128) (-688128) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨116,12⟩ ⟨0,0⟩ ⟨26,57⟩ 2) (.leaf ⟨52,4⟩ ⟨0,0⟩ ⟨13,34⟩ 2)) (.leaf ⟨110,-2⟩ ⟨0,0⟩ ⟨29,41⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨120,16⟩ ⟨0,0⟩ ⟨26,57⟩ 2) (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨35,68⟩ 2)) (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨29,41⟩ 4)))
private theorem c_48 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (688128) (-688128) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (688128) (-688128) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,92⟩ 4) (.leaf ⟨47,-104⟩ ⟨0,0⟩ ⟨128,-16⟩ 4)) (.splitX3 (.leaf ⟨110,0⟩ ⟨0,0⟩ ⟨34,67⟩ 3) (.leaf ⟨68,-131⟩ ⟨0,0⟩ ⟨128,-4⟩ 4)))
private theorem c_50 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (753664) (-688128) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (720896) (-688128) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY3 t_46 t_51
private theorem c_52 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (720896) (-720896) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_46 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-42⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨78,22⟩ ⟨0,0⟩ 7)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,122⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,93⟩ 4)))
private theorem c_53 : checkTwoVarTree false (-966656) (303104) (16384) (8192) (688128) (-753664) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,26⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨118,-58⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,122⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨94,10⟩ ⟨0,0⟩ 3))))
private theorem c_54 : checkTwoVarTree false (-966656) (319488) (16384) (8192) (688128) (-753664) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (688128) (-753664) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨64,-8⟩ ⟨0,0⟩ ⟨25,49⟩ 3)) .skip) (.splitY2 (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨23,69⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,93⟩ 4)) (.splitX3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨21,69⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,93⟩ 4))))
private theorem c_56 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (688128) (-753664) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (688128) (-753664) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨23,-118⟩ ⟨0,0⟩ ⟨128,-24⟩ 4) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨49,-118⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip))) .skip)
private theorem c_58 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (753664) (-753664) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (720896) (-753664) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,41⟩ 1) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨29,68⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,42⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨23,69⟩ 2)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,42⟩ 3))))
private theorem c_60 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (688128) (-688128) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨56,6⟩ ⟨0,0⟩ ⟨17,46⟩ 5) (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨67,113⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,-6⟩ ⟨0,0⟩ ⟨30,45⟩ 3)))
private theorem c_61 : checkTwoVarTree false (-966656) (303104) (16384) (8192) (753664) (-688128) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨86,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨60,113⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨96,44⟩ ⟨0,0⟩ 3))))
private theorem c_62 : checkTwoVarTree false (-966656) (319488) (16384) (8192) (753664) (-688128) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (753664) (-688128) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨120,6⟩ ⟨0,0⟩ ⟨43,93⟩ 6) .skip) (.splitX3 (.leaf ⟨116,-4⟩ ⟨0,0⟩ ⟨34,67⟩ 2) (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨53,91⟩ 3)))
private theorem c_64 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (753664) (-688128) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (753664) (-688128) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_60 t_65
private theorem c_66 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (720896) (-688128) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_60 c_65
private def t_67 : TwoVarTree := .splitY3 t_59 t_66
private theorem c_67 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (720896) (-720896) (65536) (65536) t_67 = true := combine_splitY3 (by decide) c_59 c_66
private def t_68 : TwoVarTree := .splitY2 t_52 t_67
private theorem c_68 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (720896) (-720896) (65536) (65536) t_68 = true := combine_splitY2 (by decide) c_52 c_67
private def t_69 : TwoVarTree := .splitX2 t_39 t_68
private theorem c_69 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (720896) (-720896) (65536) (65536) t_69 = true := combine_splitX2 (by decide) c_39 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_70 : checkTwoVarTree false (-1015808) (344064) (32768) (16384) (720896) (-720896) (65536) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6))) .skip))) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) .skip))))
private theorem c_71 : checkTwoVarTree false (-1015808) (376832) (32768) (16384) (720896) (-720896) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (720896) (-720896) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,61⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨32,93⟩ 4))) (.splitY3 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_73 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (688128) (-753664) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,93⟩ 4) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,69⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,94⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,93⟩ 5) .skip) (.splitX3 (.leaf ⟨56,2⟩ ⟨0,0⟩ ⟨10,35⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,94⟩ 5))))
private theorem c_74 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (688128) (-753664) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (688128) (-753664) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨49,-118⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨25,59⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,0⟩ ⟨0,0⟩ 6))) .skip)
private theorem c_76 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (753664) (-753664) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (720896) (-753664) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,69⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,69⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_78 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (688128) (-688128) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨60,113⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨88,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-48⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,1⟩ ⟨120,-52⟩ ⟨0,0⟩ 7)))
private theorem c_79 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (753664) (-688128) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,-2⟩ ⟨0,0⟩ ⟨49,93⟩ 4) .skip) (.splitX3 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨17,34⟩ 2) (.leaf ⟨132,-8⟩ ⟨0,0⟩ ⟨52,91⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨128,6⟩ ⟨0,0⟩ ⟨43,94⟩ 4) .skip) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨17,34⟩ 2) (.leaf ⟨34,-3⟩ ⟨0,0⟩ ⟨13,23⟩ 3))))
private theorem c_80 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (753664) (-688128) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (753664) (-688128) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX3 t_78 t_81
private theorem c_82 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (720896) (-688128) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitY3 t_77 t_82
private theorem c_83 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (720896) (-720896) (65536) (65536) t_83 = true := combine_splitY3 (by decide) c_77 c_82
private def t_84 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_84 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (688128) (-753664) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,94⟩ 8) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,61⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,95⟩ 6)))
private theorem c_85 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (688128) (-753664) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨98,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨96,46⟩ ⟨0,0⟩ 5)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,61⟩ 6)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨90,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,-1⟩ ⟨94,24⟩ ⟨0,0⟩ 8))))
private theorem c_86 : checkTwoVarTree false (-933888) (385024) (16384) (8192) (688128) (-753664) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (688128) (-753664) (32768) (32768) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX2 t_84 t_87
private theorem c_88 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (688128) (-753664) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨29,-59⟩ ⟨0,0⟩ ⟨64,2⟩ 4) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨128,20⟩ ⟨0,0⟩ ⟨33,118⟩ 4) .skip))))
private theorem c_89 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (753664) (-753664) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (720896) (-753664) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))
private theorem c_91 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (688128) (-688128) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 5))
private theorem c_92 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (753664) (-688128) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,94⟩ 5) (.leaf ⟨126,10⟩ ⟨0,0⟩ ⟨50,113⟩ 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨17,34⟩ 2) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨13,23⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,94⟩ 5) (.leaf ⟨136,-4⟩ ⟨0,0⟩ ⟨64,113⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨13,23⟩ 4))))
private theorem c_93 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (753664) (-688128) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (753664) (-688128) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_91 t_94
private theorem c_95 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (720896) (-688128) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitY3 t_90 t_95
private theorem c_96 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (720896) (-720896) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_90 c_95
private def t_97 : TwoVarTree := .splitY2 t_83 t_96
private theorem c_97 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (720896) (-720896) (65536) (65536) t_97 = true := combine_splitY2 (by decide) c_83 c_96
private def t_98 : TwoVarTree := .splitX2 t_72 t_97
private theorem c_98 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (720896) (-720896) (65536) (65536) t_98 = true := combine_splitX2 (by decide) c_72 c_97
private def t_99 : TwoVarTree := .splitY2 t_69 t_98
private theorem c_99 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (720896) (-720896) (65536) (65536) t_99 = true := combine_splitY2 (by decide) c_69 c_98
private def t_100 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 .skip (.splitX2 (.splitX3 (.leaf ⟨57,-152⟩ ⟨0,0⟩ ⟨112,6⟩ 4) .skip) .skip)) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨120,8⟩ ⟨0,0⟩ ⟨21,70⟩ 3) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨71,-143⟩ ⟨0,0⟩ ⟨112,14⟩ 2)) .skip)))) .skip)) .skip)
private theorem c_100 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (720896) (-753664) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨26,41⟩ 2) (.leaf ⟨28,1⟩ ⟨0,0⟩ ⟨7,17⟩ 3)) (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨29,42⟩ 5)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨54,0⟩ ⟨0,0⟩ ⟨13,21⟩ 2) (.leaf ⟨47,-68⟩ ⟨0,0⟩ ⟨48,8⟩ 3)) (.leaf ⟨132,-2⟩ ⟨0,0⟩ ⟨29,42⟩ 4)) (.splitY3 .skip (.leaf ⟨138,0⟩ ⟨0,0⟩ ⟨29,42⟩ 3))))
private theorem c_101 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (688128) (-688128) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨33,-67⟩ ⟨0,0⟩ ⟨48,0⟩ 3) .skip)) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨45,-143⟩ ⟨0,0⟩ ⟨112,-16⟩ 5)) .skip) (.splitX3 (.leaf ⟨134,0⟩ ⟨0,0⟩ ⟨35,68⟩ 2) .skip)) .skip))
private theorem c_102 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (753664) (-688128) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (720896) (-688128) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY3 t_100 t_103
private theorem c_104 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (720896) (-720896) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_100 c_103
private def t_105 : TwoVarTree := .splitX2 t_99 t_104
private theorem c_105 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (720896) (-720896) (65536) (65536) t_105 = true := combine_splitX2 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitX3 t_30 t_105
private theorem c_106 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (655360) (-720896) (131072) (65536) t_106 = true := combine_splitX3 (by decide) c_30 c_105
private def t_107 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_107 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (589824) (-589824) (65536) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_108 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (720896) (-589824) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨24,41⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,41⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨24,41⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,41⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_109 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (720896) (-589824) (65536) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (720896) (-589824) (65536) (65536) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_111 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (720896) (-589824) (65536) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (720896) (-589824) (65536) (65536) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,25⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_113 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (720896) (-589824) (65536) (65536) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (720896) (-589824) (65536) (65536) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX3 t_107 t_114
private theorem c_115 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (655360) (-589824) (131072) (65536) t_115 = true := combine_splitX3 (by decide) c_107 c_114
private def t_116 : TwoVarTree := .splitY3 t_106 t_115
private theorem c_116 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (655360) (-655360) (131072) (131072) t_116 = true := combine_splitY3 (by decide) c_106 c_115

def s2_tree_42 : TwoVarTree := t_116
theorem s2_cert_42 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (655360) (-655360) (131072) (131072) s2_tree_42 = true := c_116

end DualSmale
