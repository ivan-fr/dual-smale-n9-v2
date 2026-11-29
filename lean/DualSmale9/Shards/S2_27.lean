import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_0 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (327680) (-851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (294912) (-884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨-1,112⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_2 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (360448) (-884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨60,0⟩ ⟨0,0⟩ ⟨-2,39⟩ 3) (.leaf ⟨50,0⟩ ⟨0,0⟩ ⟨0,37⟩ 5)) (.leaf ⟨104,-2⟩ ⟨0,0⟩ ⟨0,51⟩ 6))
private theorem c_3 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (360448) (-884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (360448) (-884736) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (327680) (-884736) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_6 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (327680) (-819200) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (327680) (-851968) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_8 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (294912) (-884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨-2,39⟩ 3) (.leaf ⟨50,0⟩ ⟨0,0⟩ ⟨0,37⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.splitX3 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨-4,79⟩ 3) (.leaf ⟨52,0⟩ ⟨0,0⟩ ⟨0,37⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_9 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (360448) (-884736) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (327680) (-884736) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_11 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (327680) (-819200) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (327680) (-851968) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_7 t_12
private theorem c_13 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (327680) (-851968) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX2 t_0 t_13
private theorem c_14 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (327680) (-851968) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_15 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (327680) (-851968) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨54,0⟩ ⟨0,0⟩ ⟨0,37⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,75⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))))
private theorem c_16 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (327680) (-884736) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_17 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (327680) (-819200) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (327680) (-851968) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_19 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (327680) (-851968) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (327680) (-851968) (65536) (65536) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_15 t_20
private theorem c_21 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (327680) (-851968) (65536) (65536) t_21 = true := combine_splitX2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .splitY2 t_14 t_21
private theorem c_22 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (327680) (-851968) (65536) (65536) t_22 = true := combine_splitY2 (by decide) c_14 c_21
private def t_23 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_23 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (294912) (-884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨45,-3⟩ ⟨0,0⟩ ⟨0,28⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,74⟩ 3)) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨0,13⟩ 4)) (.splitY3 .skip (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨1,52⟩ 5))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨44,0⟩ ⟨0,0⟩ ⟨-1,24⟩ 3) (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨0,75⟩ 7)) (.leaf ⟨33,0⟩ ⟨0,0⟩ ⟨0,13⟩ 4)) (.splitY3 .skip (.leaf ⟨43,0⟩ ⟨0,0⟩ ⟨0,16⟩ 3))))
private theorem c_24 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (360448) (-884736) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (327680) (-884736) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_26 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (327680) (-819200) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (327680) (-851968) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_22 t_27
private theorem c_28 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (327680) (-851968) (65536) (65536) t_28 = true := combine_splitX2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_29 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (425984) (-884736) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (491520) (-884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨98,-14⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨94,-16⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,12⟩ ⟨0,0⟩ 4)))
private theorem c_31 : checkTwoVarTree false (-999424) (270336) (16384) (8192) (491520) (-884736) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨98,-16⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_32 : checkTwoVarTree false (-999424) (286720) (16384) (8192) (491520) (-884736) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (491520) (-884736) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (491520) (-884736) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX3 t_29 t_34
private theorem c_35 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (458752) (-884736) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_36 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (458752) (-819200) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (458752) (-851968) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨116,18⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨120,32⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))))
private theorem c_38 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (458752) (-884736) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7))))
private theorem c_39 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (458752) (-819200) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (458752) (-851968) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_37 t_40
private theorem c_41 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (458752) (-851968) (65536) (65536) t_41 = true := combine_splitY2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨124,-34⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-6⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨128,-10⟩ ⟨0,0⟩ ⟨23,127⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-40⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨15,127⟩ 3) (.leaf ⟨-1,1⟩ ⟨124,-36⟩ ⟨0,0⟩ 3)))))
private theorem c_42 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (425984) (-901120) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 5))
private theorem c_43 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (425984) (-868352) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (425984) (-884736) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-20⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨102,-6⟩ ⟨-1,-1⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-24⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨124,-24⟩ ⟨0,0⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8))
private theorem c_45 : checkTwoVarTree false (-966656) (286720) (16384) (8192) (425984) (-884736) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (425984) (-884736) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨5,-69⟩ ⟨0,0⟩ ⟨64,8⟩ 3) (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨4,89⟩ 2)) (.splitY3 .skip (.leaf ⟨126,-18⟩ ⟨0,0⟩ ⟨28,105⟩ 3))) (.splitX3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨6,79⟩ 3) (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨11,74⟩ 5)))
private theorem c_47 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (425984) (-884736) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (425984) (-884736) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-2⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_49 : checkTwoVarTree false (-966656) (303104) (16384) (8192) (425984) (-884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-6⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,42⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_50 : checkTwoVarTree false (-966656) (319488) (16384) (8192) (425984) (-884736) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (425984) (-884736) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨124,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨98,4⟩ ⟨-1,-1⟩ 3)) (.splitY3 (.leaf ⟨120,-6⟩ ⟨0,0⟩ ⟨5,105⟩ 3) (.leaf ⟨52,0⟩ ⟨0,0⟩ ⟨2,37⟩ 2))) (.splitY3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨17,127⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,105⟩ 3))) (.splitX3 (.leaf ⟨142,0⟩ ⟨0,0⟩ ⟨5,80⟩ 2) (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨9,75⟩ 4)))
private theorem c_52 : checkTwoVarTree false (-933888) (303104) (16384) (8192) (425984) (-884736) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,0⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨124,-2⟩ ⟨0,0⟩ ⟨5,105⟩ 3) (.leaf ⟨-1,1⟩ ⟨130,-46⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,1⟩ ⟨120,-48⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨98,24⟩ ⟨0,0⟩ 3))))
private theorem c_53 : checkTwoVarTree false (-933888) (319488) (16384) (8192) (409600) (-901120) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-13,-64⟩ ⟨0,0⟩ ⟨64,-4⟩ 3) (.leaf ⟨-1,1⟩ ⟨106,-8⟩ ⟨-1,-1⟩ 2)) (.leaf ⟨-1,1⟩ ⟨128,-40⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨64,-10⟩ ⟨0,0⟩ ⟨6,53⟩ 3)))
private theorem c_54 : checkTwoVarTree false (-933888) (319488) (16384) (8192) (442368) (-901120) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-933888) (319488) (16384) (8192) (425984) (-901120) (32768) (16384) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨114,-12⟩ ⟨0,0⟩ ⟨11,75⟩ 3))
private theorem c_56 : checkTwoVarTree false (-933888) (319488) (16384) (8192) (425984) (-868352) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-933888) (319488) (16384) (8192) (425984) (-884736) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY2 t_52 t_57
private theorem c_58 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (425984) (-884736) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_52 c_57
private def t_59 : TwoVarTree := .splitX2 t_51 t_58
private theorem c_59 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (425984) (-884736) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_51 c_58
private def t_60 : TwoVarTree := .splitY2 t_48 t_59
private theorem c_60 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (425984) (-884736) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_48 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨33,-151⟩ ⟨-1,0⟩ ⟨196,0⟩ 3) .skip) (.splitX2 (.splitY2 (.leaf ⟨39,-143⟩ ⟨-1,0⟩ ⟨188,0⟩ 3) (.leaf ⟨15,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨13,-126⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) (.splitX2 (.leaf ⟨21,-130⟩ ⟨0,0⟩ ⟨128,6⟩ 6) (.leaf ⟨-7,-67⟩ ⟨0,0⟩ ⟨64,-12⟩ 6))))
private theorem c_61 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (475136) (-901120) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-16⟩ ⟨0,0⟩ 7) .skip) (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,-6⟩ ⟨-1,-1⟩ 3) .skip)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨-14,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.splitX2 (.splitY2 (.leaf ⟨-15,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨-15,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) .skip)))
private theorem c_62 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (507904) (-901120) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (491520) (-901120) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-42⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨126,-34⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,-24⟩ ⟨0,0⟩ ⟨31,124⟩ 4) (.leaf ⟨-1,1⟩ ⟨120,-32⟩ ⟨0,0⟩ 4))))
private theorem c_64 : checkTwoVarTree false (-966656) (270336) (16384) (8192) (491520) (-868352) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨96,-6⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨98,-14⟩ ⟨-1,-1⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,16⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨120,-24⟩ ⟨0,0⟩ 3))))
private theorem c_65 : checkTwoVarTree false (-966656) (286720) (16384) (8192) (491520) (-868352) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (491520) (-868352) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨7,-134⟩ ⟨0,0⟩ ⟨112,-10⟩ 3) (.leaf ⟨104,-2⟩ ⟨0,0⟩ ⟨13,73⟩ 2)) (.splitY3 .skip (.leaf ⟨128,-12⟩ ⟨0,0⟩ ⟨25,103⟩ 3)))
private theorem c_67 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (491520) (-868352) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (491520) (-868352) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨110,24⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨92,-12⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 3))))
private theorem c_69 : checkTwoVarTree false (-966656) (311296) (16384) (16384) (491520) (-868352) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,69⟩ 2)) (.splitY3 (.leaf ⟨136,-24⟩ ⟨0,0⟩ ⟨31,124⟩ 4) (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨25,103⟩ 3)))
private theorem c_70 : checkTwoVarTree false (-933888) (303104) (16384) (8192) (491520) (-868352) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,69⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨124,-14⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,1⟩ ⟨124,-48⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨112,-44⟩ ⟨0,0⟩ 5)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨112,-60⟩ ⟨0,0⟩ 4)))))
private theorem c_71 : checkTwoVarTree false (-933888) (319488) (16384) (8192) (491520) (-868352) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree false (-933888) (311296) (16384) (16384) (491520) (-868352) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (491520) (-868352) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitY2 t_68 t_73
private theorem c_74 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (491520) (-868352) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_68 c_73
private def t_75 : TwoVarTree := .splitY3 t_63 t_74
private theorem c_75 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (491520) (-884736) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_63 c_74
private def t_76 : TwoVarTree := .splitX3 t_60 t_75
private theorem c_76 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (458752) (-884736) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_60 c_75
private def t_77 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,29⟩ 3)
private theorem c_77 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (425984) (-819200) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,8⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_78 : checkTwoVarTree false (-966656) (278528) (16384) (16384) (491520) (-819200) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨140,-4⟩ ⟨0,0⟩ ⟨15,78⟩ 3) (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨9,36⟩ 4)) (.leaf ⟨58,-2⟩ ⟨0,0⟩ ⟨6,25⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨116,4⟩ ⟨0,0⟩ ⟨9,63⟩ 3) (.leaf ⟨112,-8⟩ ⟨0,0⟩ ⟨18,73⟩ 4)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,25⟩ 3)))
private theorem c_79 : checkTwoVarTree false (-933888) (278528) (16384) (16384) (491520) (-819200) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (491520) (-819200) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX3 t_77 t_80
private theorem c_81 : checkTwoVarTree false (-950272) (278528) (32768) (16384) (458752) (-819200) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_77 c_80
private def t_82 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)
private theorem c_82 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (425984) (-819200) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨118,4⟩ ⟨0,0⟩ ⟨9,63⟩ 2) (.leaf ⟨114,-16⟩ ⟨0,0⟩ ⟨20,73⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨118,-4⟩ ⟨0,0⟩ ⟨18,73⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_83 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (491520) (-819200) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree false (-950272) (311296) (32768) (16384) (458752) (-819200) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_81 t_84
private theorem c_85 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (458752) (-819200) (65536) (32768) t_85 = true := combine_splitY2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitY3 t_76 t_85
private theorem c_86 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (458752) (-851968) (65536) (65536) t_86 = true := combine_splitY3 (by decide) c_76 c_85
private def t_87 : TwoVarTree := .splitX2 t_41 t_86
private theorem c_87 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (458752) (-851968) (65536) (65536) t_87 = true := combine_splitX2 (by decide) c_41 c_86
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))))
private theorem c_88 : checkTwoVarTree false (-1015808) (344064) (32768) (16384) (458752) (-851968) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))))
private theorem c_89 : checkTwoVarTree false (-1015808) (376832) (32768) (16384) (458752) (-851968) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (458752) (-851968) (65536) (65536) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_91 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (425984) (-884736) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,-10⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-60⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨124,-54⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,12⟩ ⟨0,0⟩ 7) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨94,6⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨124,-52⟩ ⟨0,0⟩ 3))))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨9,75⟩ 4)))
private theorem c_92 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (425984) (-884736) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,-1⟩ ⟨120,56⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨116,-52⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨120,-50⟩ ⟨0,0⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_93 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (425984) (-884736) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (425984) (-884736) (32768) (32768) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX2 t_91 t_94
private theorem c_95 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (425984) (-884736) (32768) (32768) t_95 = true := combine_splitX2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨118,20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨100,30⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,28⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-12⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 3))))
private theorem c_96 : checkTwoVarTree false (-966656) (335872) (16384) (8192) (491520) (-884736) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_97 : checkTwoVarTree false (-966656) (352256) (16384) (8192) (491520) (-884736) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (491520) (-884736) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨112,-6⟩ ⟨0,0⟩ ⟨17,102⟩ 4)) .skip) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,35⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,-56⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨90,-6⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨120,-48⟩ ⟨0,0⟩ 3))))))
private theorem c_99 : checkTwoVarTree false (-933888) (335872) (16384) (8192) (491520) (-884736) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-56⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨124,-54⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨110,-8⟩ ⟨0,0⟩ ⟨17,98⟩ 3))) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨120,-46⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨120,-42⟩ ⟨0,0⟩ 5)) .skip))
private theorem c_100 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (491520) (-901120) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,35⟩ 3) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨120,14⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-52⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨120,-40⟩ ⟨0,0⟩ 3))))
private theorem c_101 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (491520) (-868352) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY3 t_100 t_101
private theorem c_102 : checkTwoVarTree false (-933888) (352256) (16384) (8192) (491520) (-884736) (32768) (32768) t_102 = true := combine_splitY3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY2 t_99 t_102
private theorem c_103 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (491520) (-884736) (32768) (32768) t_103 = true := combine_splitY2 (by decide) c_99 c_102
private def t_104 : TwoVarTree := .splitX2 t_98 t_103
private theorem c_104 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (491520) (-884736) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_98 c_103
private def t_105 : TwoVarTree := .splitX3 t_95 t_104
private theorem c_105 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (458752) (-884736) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_95 c_104
private def t_106 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,73⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))))
private theorem c_106 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (458752) (-819200) (65536) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (458752) (-851968) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_108 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (425984) (-884736) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,70⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨100,-4⟩ ⟨-1,-1⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,24⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_109 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (425984) (-884736) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (425984) (-884736) (32768) (32768) t_110 = true := combine_splitX2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,-12⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_111 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (491520) (-884736) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨98,-4⟩ ⟨-1,-1⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨126,-40⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨120,-38⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,1⟩ ⟨126,-42⟩ ⟨0,0⟩ 5) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,-40⟩ ⟨0,0⟩ 4))))
private theorem c_112 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (491520) (-884736) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-4⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨-1,1⟩ ⟨128,-28⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,12⟩ ⟨0,0⟩ 3))))
private theorem c_113 : checkTwoVarTree false (-933888) (385024) (16384) (8192) (491520) (-884736) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (491520) (-884736) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX2 t_111 t_114
private theorem c_115 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (491520) (-884736) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_111 c_114
private def t_116 : TwoVarTree := .splitX3 t_110 t_115
private theorem c_116 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (458752) (-884736) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_110 c_115
private def t_117 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))
private theorem c_117 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (458752) (-819200) (65536) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY3 t_116 t_117
private theorem c_118 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (458752) (-851968) (65536) (65536) t_118 = true := combine_splitY3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitY2 t_107 t_118
private theorem c_119 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (458752) (-851968) (65536) (65536) t_119 = true := combine_splitY2 (by decide) c_107 c_118
private def t_120 : TwoVarTree := .splitX2 t_90 t_119
private theorem c_120 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (458752) (-851968) (65536) (65536) t_120 = true := combine_splitX2 (by decide) c_90 c_119
private def t_121 : TwoVarTree := .splitY2 t_87 t_120
private theorem c_121 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (458752) (-851968) (65536) (65536) t_121 = true := combine_splitY2 (by decide) c_87 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨-27,-151⟩ ⟨0,0⟩ ⟨112,-16⟩ 3)) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨43,2⟩ ⟨0,0⟩ ⟨0,24⟩ 3) (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨10,75⟩ 8)) .skip))
private theorem c_122 : checkTwoVarTree false (-851968) (294912) (65536) (32768) (425984) (-884736) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨4,71⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,99⟩ 4) (.leaf ⟨144,-2⟩ ⟨0,0⟩ ⟨12,107⟩ 3))) (.splitX3 (.leaf ⟨98,-2⟩ ⟨0,0⟩ ⟨3,49⟩ 3) (.leaf ⟨128,-2⟩ ⟨0,0⟩ ⟨9,76⟩ 5))) (.splitY3 .skip (.splitX3 (.leaf ⟨25,1⟩ ⟨0,0⟩ ⟨0,12⟩ 3) .skip)))
private theorem c_123 : checkTwoVarTree false (-851968) (360448) (65536) (32768) (425984) (-884736) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (425984) (-884736) (32768) (32768) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,99⟩ 5)) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,69⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,70⟩ 4) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨24,-151⟩ ⟨0,0⟩ ⟨112,-6⟩ 3)) .skip) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨120,-36⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨112,-42⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨120,-40⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,-42⟩ ⟨0,0⟩ 3)) .skip)) .skip))) .skip)))
private theorem c_125 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (491520) (-884736) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX3 t_124 t_125
private theorem c_126 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (458752) (-884736) (65536) (32768) t_126 = true := combine_splitX3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_127 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (425984) (-819200) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨11,1⟩ ⟨0,0⟩ ⟨0,6⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,73⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 .skip (.leaf ⟨134,0⟩ ⟨0,0⟩ ⟨13,50⟩ 7)))
private theorem c_128 : checkTwoVarTree false (-851968) (294912) (65536) (32768) (491520) (-819200) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨100,0⟩ ⟨0,0⟩ ⟨9,48⟩ 3) (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨9,37⟩ 4)) (.leaf ⟨118,8⟩ ⟨0,0⟩ ⟨7,44⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,45⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitY3 .skip (.leaf ⟨12,0⟩ ⟨0,0⟩ ⟨1,4⟩ 6)))
private theorem c_129 : checkTwoVarTree false (-851968) (360448) (65536) (32768) (491520) (-819200) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (491520) (-819200) (32768) (32768) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := .splitX3 t_127 t_130
private theorem c_131 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (458752) (-819200) (65536) (32768) t_131 = true := combine_splitX3 (by decide) c_127 c_130
private def t_132 : TwoVarTree := .splitY3 t_126 t_131
private theorem c_132 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (458752) (-851968) (65536) (65536) t_132 = true := combine_splitY3 (by decide) c_126 c_131
private def t_133 : TwoVarTree := .splitX2 t_121 t_132
private theorem c_133 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (458752) (-851968) (65536) (65536) t_133 = true := combine_splitX2 (by decide) c_121 c_132
private def t_134 : TwoVarTree := .splitX3 t_28 t_133
private theorem c_134 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (393216) (-851968) (131072) (65536) t_134 = true := combine_splitX3 (by decide) c_28 c_133

def s2_tree_27 : TwoVarTree := t_134
theorem s2_cert_27 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (393216) (-851968) (131072) (65536) s2_tree_27 = true := c_134

end DualSmale
