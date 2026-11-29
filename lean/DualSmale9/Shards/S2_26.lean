import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (458752) (-1015808) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (-1032192) (278528) (16384) (16384) (425984) (-950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,26⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,-20⟩ ⟨-1,-1⟩ 7)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,12⟩ ⟨0,0⟩ 4) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,12⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨112,-24⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,28⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,26⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨100,-12⟩ ⟨-1,-1⟩ 4))))
private theorem c_2 : checkTwoVarTree false (-999424) (270336) (16384) (8192) (425984) (-950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,14⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨106,-16⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨-1,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-12⟩ ⟨-1,-1⟩ 3))))
private theorem c_3 : checkTwoVarTree false (-999424) (286720) (16384) (8192) (425984) (-950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-999424) (278528) (16384) (16384) (425984) (-950272) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (425984) (-950272) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨96,-16⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨102,16⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨100,-16⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨98,-22⟩ ⟨-1,-1⟩ 3))))))
private theorem c_6 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (491520) (-950272) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-1015808) (278528) (32768) (16384) (458752) (-950272) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree false (-1032192) (311296) (16384) (16384) (425984) (-950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,4⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,34⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,24⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 3))))
private theorem c_9 : checkTwoVarTree false (-999424) (303104) (16384) (8192) (425984) (-950272) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,40⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨104,40⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨124,38⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨118,28⟩ ⟨0,0⟩ 6)))
private theorem c_10 : checkTwoVarTree false (-999424) (319488) (16384) (8192) (425984) (-950272) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-999424) (311296) (16384) (16384) (425984) (-950272) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (425984) (-950272) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,36⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨110,-12⟩ ⟨-1,-1⟩ 3)))) (.splitY3 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨116,34⟩ ⟨0,0⟩ 4)))))
private theorem c_13 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (491520) (-950272) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-1015808) (311296) (32768) (16384) (458752) (-950272) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_7 t_14
private theorem c_15 : checkTwoVarTree false (-1015808) (294912) (32768) (32768) (458752) (-950272) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨138,16⟩ ⟨0,-1⟩ ⟨8,200⟩ 5)) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨144,20⟩ ⟨0,-1⟩ ⟨8,184⟩ 4) (.leaf ⟨144,30⟩ ⟨0,-1⟩ ⟨-9,178⟩ 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,128⟩ 5) (.splitX2 (.leaf ⟨62,0⟩ ⟨0,0⟩ ⟨3,64⟩ 5) (.leaf ⟨5,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))) (.splitY3 (.leaf ⟨138,16⟩ ⟨0,-1⟩ ⟨17,213⟩ 5) (.leaf ⟨148,20⟩ ⟨0,-1⟩ ⟨12,199⟩ 5))))
private theorem c_16 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (425984) (-950272) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 .skip (.leaf ⟨142,32⟩ ⟨0,-1⟩ ⟨7,216⟩ 4)) .skip))
private theorem c_17 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (491520) (-950272) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-950272) (294912) (32768) (32768) (458752) (-950272) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree false (-983040) (294912) (65536) (32768) (458752) (-950272) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_20 : checkTwoVarTree false (-1015808) (360448) (32768) (32768) (458752) (-950272) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,36⟩ ⟨0,0⟩ 4) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,40⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,0⟩ ⟨-1,-1⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,42⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,-6⟩ ⟨-1,-1⟩ 4))))
private theorem c_21 : checkTwoVarTree false (-966656) (335872) (16384) (8192) (425984) (-950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨116,-4⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,38⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨104,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,-10⟩ ⟨0,0⟩ 3) .skip))
private theorem c_22 : checkTwoVarTree false (-966656) (352256) (16384) (8192) (425984) (-966656) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,-6⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-20⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨102,10⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨104,0⟩ ⟨0,0⟩ 3))))
private theorem c_23 : checkTwoVarTree false (-966656) (352256) (16384) (8192) (425984) (-933888) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-966656) (352256) (16384) (8192) (425984) (-950272) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree false (-966656) (344064) (16384) (16384) (425984) (-950272) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,128⟩ 6) (.leaf ⟨64,-6⟩ ⟨0,0⟩ ⟨3,64⟩ 5)) (.splitY3 .skip (.leaf ⟨-16,-127⟩ ⟨0,0⟩ ⟨128,0⟩ 6))))
private theorem c_26 : checkTwoVarTree false (-933888) (344064) (16384) (16384) (425984) (-950272) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (425984) (-950272) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,42⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨100,-8⟩ ⟨-1,-1⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,38⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,0⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-12⟩ ⟨0,0⟩ 3) .skip)))) .skip)
private theorem c_28 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (491520) (-950272) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree false (-950272) (344064) (32768) (16384) (458752) (-950272) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,-14⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-6⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,-10⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,4⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,4⟩ ⟨0,0⟩ 3))))
private theorem c_30 : checkTwoVarTree false (-966656) (368640) (16384) (8192) (425984) (-950272) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨122,12⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨122,12⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨124,8⟩ ⟨0,0⟩ 4)))
private theorem c_31 : checkTwoVarTree false (-966656) (385024) (16384) (8192) (425984) (-950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-966656) (376832) (16384) (16384) (425984) (-950272) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨104,0⟩ ⟨-1,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨96,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨128,-40⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨100,4⟩ ⟨-1,-1⟩ 3)))) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨126,-42⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨98,0⟩ ⟨-1,-1⟩ 3)) .skip)))
private theorem c_33 : checkTwoVarTree false (-933888) (368640) (16384) (8192) (425984) (-950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 5) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨98,6⟩ ⟨-1,-1⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,36⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,1⟩ ⟨100,2⟩ ⟨-1,-1⟩ 2))))))
private theorem c_34 : checkTwoVarTree false (-933888) (385024) (16384) (8192) (425984) (-950272) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-933888) (376832) (16384) (16384) (425984) (-950272) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (425984) (-950272) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,-10⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨124,12⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨106,-6⟩ ⟨-1,-1⟩ 3) .skip) .skip))))
private theorem c_37 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (491520) (-950272) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-950272) (376832) (32768) (16384) (458752) (-950272) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_29 t_38
private theorem c_39 : checkTwoVarTree false (-950272) (360448) (32768) (32768) (458752) (-950272) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_29 c_38
private def t_40 : TwoVarTree := .splitX2 t_20 t_39
private theorem c_40 : checkTwoVarTree false (-983040) (360448) (65536) (32768) (458752) (-950272) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_20 c_39
private def t_41 : TwoVarTree := .splitY2 t_19 t_40
private theorem c_41 : checkTwoVarTree false (-983040) (327680) (65536) (65536) (458752) (-950272) (65536) (32768) t_41 = true := combine_splitY2 (by decide) c_19 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨108,-10⟩ ⟨0,0⟩ ⟨5,99⟩ 7))) .skip) .skip))) .skip)
private theorem c_42 : checkTwoVarTree false (-851968) (327680) (65536) (65536) (458752) (-950272) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (458752) (-950272) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY3 t_0 t_43
private theorem c_44 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (458752) (-983040) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_0 c_43

def s2_tree_26 : TwoVarTree := t_44
theorem s2_cert_26 : checkTwoVarTree false (-917504) (327680) (131072) (65536) (458752) (-983040) (65536) (65536) s2_tree_26 = true := c_44

end DualSmale
