import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨136,-4⟩ ⟨0,0⟩ ⟨29,80⟩ 3) (.leaf ⟨104,-4⟩ ⟨0,0⟩ ⟨31,73⟩ 5))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,49⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_0 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (557056) (-753664) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,1⟩ ⟨118,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨102,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨108,8⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨64,-8⟩ ⟨0,0⟩ ⟨24,63⟩ 3) (.leaf ⟨13,-70⟩ ⟨0,0⟩ ⟨64,-8⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,108⟩ 4))
private theorem c_1 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (606208) (-770048) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,125⟩ 3) (.leaf ⟨128,-26⟩ ⟨0,0⟩ ⟨64,125⟩ 3))
private theorem c_2 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (638976) (-770048) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (622592) (-770048) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,108⟩ 6) (.splitY3 .skip (.leaf ⟨2,-31⟩ ⟨0,0⟩ ⟨32,-6⟩ 3)))
private theorem c_4 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (622592) (-770048) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (622592) (-770048) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨120,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-18⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,1⟩ ⟨124,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨108,-8⟩ ⟨0,0⟩ 3))))
private theorem c_6 : checkTwoVarTree false (-1032192) (81920) (16384) (16384) (622592) (-770048) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨124,10⟩ ⟨0,0⟩ ⟨17,109⟩ 6) (.splitY3 (.leaf ⟨17,-110⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,10⟩ ⟨0,0⟩ ⟨20,125⟩ 3)))
private theorem c_7 : checkTwoVarTree false (-999424) (81920) (16384) (16384) (622592) (-770048) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (622592) (-770048) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,1⟩ ⟨132,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-12⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,1⟩ ⟨88,-4⟩ ⟨0,-1⟩ 4)) (.splitX3 (.leaf ⟨132,12⟩ ⟨0,0⟩ ⟨17,110⟩ 5) (.splitY3 (.leaf ⟨120,-8⟩ ⟨0,0⟩ ⟨35,126⟩ 3) (.leaf ⟨112,10⟩ ⟨0,0⟩ ⟨15,104⟩ 3))))
private theorem c_9 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (622592) (-770048) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (622592) (-770048) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨120,14⟩ ⟨0,0⟩ ⟨16,109⟩ 3) (.leaf ⟨48,4⟩ ⟨0,0⟩ ⟨7,38⟩ 2)) (.splitY3 (.leaf ⟨112,24⟩ ⟨0,0⟩ ⟨3,125⟩ 5) (.leaf ⟨144,-18⟩ ⟨0,0⟩ ⟨55,125⟩ 3)))
private theorem c_11 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (622592) (-770048) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (622592) (-770048) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_5 t_12
private theorem c_13 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (622592) (-770048) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,24⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨36,73⟩ 2) (.leaf ⟨128,2⟩ ⟨0,0⟩ ⟨31,109⟩ 4)))
private theorem c_14 : checkTwoVarTree false (-1015808) (16384) (32768) (16384) (622592) (-737280) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨120,-2⟩ ⟨0,0⟩ ⟨36,73⟩ 2) (.leaf ⟨128,24⟩ ⟨0,0⟩ ⟨13,110⟩ 3)) (.splitX3 (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨18,37⟩ 2) (.leaf ⟨136,16⟩ ⟨0,0⟩ ⟨23,111⟩ 3))))
private theorem c_15 : checkTwoVarTree false (-1015808) (49152) (32768) (16384) (622592) (-737280) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (622592) (-737280) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX3 (.leaf ⟨10,3⟩ ⟨0,0⟩ ⟨1,7⟩ 3) (.leaf ⟨60,26⟩ ⟨0,0⟩ ⟨-5,55⟩ 4))
private theorem c_17 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (622592) (-737280) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (622592) (-737280) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨112,-30⟩ ⟨0,0⟩ 4) (.leaf ⟨144,4⟩ ⟨0,0⟩ ⟨35,111⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨112,22⟩ ⟨0,0⟩ ⟨13,89⟩ 3))))
private theorem c_19 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (622592) (-737280) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨116,20⟩ ⟨0,0⟩ ⟨17,89⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨104,2⟩ ⟨0,0⟩ ⟨27,73⟩ 3))))
private theorem c_20 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (622592) (-737280) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (622592) (-737280) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX3 (.leaf ⟨42,18⟩ ⟨0,0⟩ ⟨1,28⟩ 3) (.leaf ⟨118,16⟩ ⟨0,0⟩ ⟨20,89⟩ 4))
private theorem c_22 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (622592) (-737280) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (622592) (-737280) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_18 t_23
private theorem c_24 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (622592) (-737280) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitY3 t_13 t_24
private theorem c_25 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (622592) (-753664) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_13 c_24
private def t_26 : TwoVarTree := .splitX3 t_0 t_25
private theorem c_26 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (589824) (-753664) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_0 c_25
private def t_27 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_27 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (589824) (-688128) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (589824) (-720896) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨44,13⟩ ⟨0,0⟩ ⟨1,28⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,49⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))
private theorem c_29 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (589824) (-720896) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (589824) (-720896) (65536) (65536) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_31 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (557056) (-753664) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_32 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (622592) (-753664) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨140,18⟩ ⟨0,0⟩ ⟨17,111⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-18⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨37,-118⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨-1,1⟩ ⟨108,-14⟩ ⟨0,0⟩ 5)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,74⟩ 2)))
private theorem c_33 : checkTwoVarTree false (-999424) (139264) (16384) (8192) (622592) (-753664) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨144,18⟩ ⟨0,0⟩ ⟨17,112⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,12⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨5,-126⟩ ⟨0,0⟩ ⟨128,-16⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-36⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨14,63⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-40⟩ ⟨0,0⟩ 3))))) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7))
private theorem c_34 : checkTwoVarTree false (-999424) (155648) (16384) (8192) (622592) (-753664) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (622592) (-753664) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (622592) (-753664) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitX3 t_31 t_36
private theorem c_37 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (589824) (-753664) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_38 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (589824) (-688128) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (589824) (-720896) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_40 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (557056) (-753664) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_41 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (622592) (-753664) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,-28⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨118,-24⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨62,20⟩ ⟨0,-1⟩ 5) (.leaf ⟨-1,1⟩ ⟨104,-18⟩ ⟨0,0⟩ 3)))) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨82,-30⟩ ⟨0,-1⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨5,25⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_42 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (622592) (-753664) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (622592) (-753664) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (589824) (-753664) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_45 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (589824) (-688128) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (589824) (-720896) (65536) (65536) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_39 t_46
private theorem c_47 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (589824) (-720896) (65536) (65536) t_47 = true := combine_splitY2 (by decide) c_39 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨25,-151⟩ ⟨0,0⟩ ⟨112,-16⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,100⟩ 7)) (.splitX3 (.leaf ⟨116,8⟩ ⟨0,0⟩ ⟨22,61⟩ 2) (.leaf ⟨85,-139⟩ ⟨0,0⟩ ⟨112,16⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_48 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (589824) (-720896) (65536) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (589824) (-720896) (65536) (65536) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,101⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,1⟩ ⟨94,-14⟩ ⟨0,-1⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_50 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (589824) (-720896) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_51 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (589824) (-720896) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (589824) (-720896) (65536) (65536) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨56,12⟩ ⟨0,0⟩ ⟨6,37⟩ 3) (.splitY3 (.leaf ⟨7,-142⟩ ⟨0,0⟩ ⟨128,-18⟩ 3) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨32,107⟩ 2))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,21⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_53 : checkTwoVarTree false (-950272) (212992) (32768) (16384) (589824) (-720896) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_54 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (557056) (-753664) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨136,-6⟩ ⟨0,0⟩ ⟨32,85⟩ 3) (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨12,51⟩ 6)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,21⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,-44⟩ ⟨0,0⟩ 6) (.leaf ⟨64,6⟩ ⟨0,0⟩ ⟨6,51⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,43⟩ 3)))
private theorem c_55 : checkTwoVarTree false (-966656) (245760) (16384) (16384) (622592) (-753664) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨120,-8⟩ ⟨0,0⟩ ⟨32,69⟩ 3) (.splitY3 .skip (.leaf ⟨120,16⟩ ⟨0,0⟩ ⟨16,87⟩ 2))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨22,43⟩ 3))
private theorem c_56 : checkTwoVarTree false (-933888) (245760) (16384) (16384) (622592) (-753664) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (622592) (-753664) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_54 t_57
private theorem c_58 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (589824) (-753664) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_59 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (589824) (-688128) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (589824) (-720896) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_53 t_60
private theorem c_61 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (589824) (-720896) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_53 c_60
private def t_62 : TwoVarTree := .splitX2 t_52 t_61
private theorem c_62 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (589824) (-720896) (65536) (65536) t_62 = true := combine_splitX2 (by decide) c_52 c_61
private def t_63 : TwoVarTree := .splitY2 t_49 t_62
private theorem c_63 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (589824) (-720896) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_49 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 .skip (.splitX2 (.splitX3 (.leaf ⟨10,5⟩ ⟨0,0⟩ ⟨0,6⟩ 3) .skip) .skip)) (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,43⟩ 3)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_64 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (589824) (-720896) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (589824) (-720896) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_30 t_65
private theorem c_66 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (589824) (-720896) (65536) (65536) t_66 = true := combine_splitY2 (by decide) c_30 c_65

def s2_tree_39 : TwoVarTree := t_66
theorem s2_cert_39 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (589824) (-720896) (65536) (65536) s2_tree_39 = true := c_66

end DualSmale
