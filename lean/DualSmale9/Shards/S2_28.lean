import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (327680) (-983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,-16⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨144,-10⟩ ⟨0,0⟩ 6))
private theorem c_1 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (294912) (-1015808) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,12⟩ ⟨0,0⟩ 5) (.splitY2 .skip (.leaf ⟨-1,1⟩ ⟨128,-28⟩ ⟨-1,0⟩ 5))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨108,12⟩ ⟨0,0⟩ 4) .skip))) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,12⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨104,20⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨110,28⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨122,18⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨110,30⟩ ⟨0,0⟩ 4))))))
private theorem c_2 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (294912) (-1015808) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (294912) (-1015808) (32768) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨132,14⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨0,-101⟩ ⟨0,0⟩ ⟨128,0⟩ 7) .skip))))
private theorem c_4 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (360448) (-1015808) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (327680) (-1015808) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨144,-28⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_6 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (294912) (-950272) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨106,14⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_7 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (294912) (-950272) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨140,16⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨138,16⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,16⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_8 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (294912) (-950272) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (294912) (-950272) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (294912) (-950272) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_11 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (360448) (-950272) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨126,-24⟩ ⟨-1,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,16⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨104,8⟩ ⟨-1,-1⟩ 4) (.leaf ⟨-1,1⟩ ⟨122,0⟩ ⟨-1,-1⟩ 4))))
private theorem c_12 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (360448) (-966656) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,36⟩ ⟨0,0⟩ 3)))
private theorem c_13 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (360448) (-933888) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (360448) (-950272) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨110,28⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,34⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨108,34⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_15 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (360448) (-950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (360448) (-950272) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_11 t_16
private theorem c_17 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (360448) (-950272) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitX3 t_10 t_17
private theorem c_18 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (327680) (-950272) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_10 c_17
private def t_19 : TwoVarTree := .splitY3 t_5 t_18
private theorem c_19 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (327680) (-983040) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_5 c_18
private def t_20 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,14⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,-6⟩ ⟨0,0⟩ 4)))) (.splitY3 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))))
private theorem c_20 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (294912) (-1015808) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-16⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨-11,-42⟩ ⟨0,0⟩ ⟨68,-12⟩ 8))) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7))))
private theorem c_21 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (360448) (-1015808) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (327680) (-1015808) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨152,-22⟩ ⟨0,0⟩ 4)))
private theorem c_23 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (294912) (-950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,-22⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨124,-12⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-24⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,-18⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_24 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (360448) (-950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (327680) (-950272) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_22 t_25
private theorem c_26 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (327680) (-983040) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitY2 t_19 t_26
private theorem c_27 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (327680) (-983040) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_19 c_26
private def t_28 : TwoVarTree := .splitX2 t_0 t_27
private theorem c_28 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (327680) (-983040) (65536) (65536) t_28 = true := combine_splitX2 (by decide) c_0 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (458752) (-983040) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (458752) (-1015808) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_31 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (425984) (-950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,16⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨118,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨102,14⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨102,0⟩ ⟨-1,-1⟩ 4))))
private theorem c_32 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (425984) (-950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,36⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨126,22⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨118,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,18⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,24⟩ ⟨0,0⟩ 4))))
private theorem c_33 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (425984) (-950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (425984) (-950272) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (425984) (-950272) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,16⟩ ⟨0,0⟩ 3) .skip) .skip)) (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨112,18⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_36 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (491520) (-950272) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (458752) (-950272) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_30 t_37
private theorem c_38 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (458752) (-983040) (65536) (65536) t_38 = true := combine_splitY3 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (458752) (-1015808) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,-12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,-14⟩ ⟨0,0⟩ 3)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_40 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (425984) (-950272) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_41 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (491520) (-950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (458752) (-950272) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY3 t_39 t_42
private theorem c_43 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (458752) (-983040) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitY2 t_38 t_43
private theorem c_44 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (458752) (-983040) (65536) (65536) t_44 = true := combine_splitY2 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .splitX2 t_29 t_44
private theorem c_45 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (458752) (-983040) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_29 c_44
private def t_46 : TwoVarTree := .splitX3 t_28 t_45
private theorem c_46 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (393216) (-983040) (131072) (65536) t_46 = true := combine_splitX3 (by decide) c_28 c_45
private def t_47 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_47 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (327680) (-851968) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (458752) (-851968) (65536) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_49 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (425984) (-884736) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_50 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (491520) (-884736) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨104,14⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨116,-14⟩ ⟨-1,-1⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_51 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (491520) (-884736) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨120,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨110,-8⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_52 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (491520) (-884736) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (491520) (-884736) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (491520) (-884736) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitX3 t_49 t_54
private theorem c_55 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (458752) (-884736) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_49 c_54
private def t_56 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_56 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (458752) (-819200) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (458752) (-851968) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_58 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (425984) (-884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_59 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (491520) (-884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (458752) (-884736) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_61 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (458752) (-819200) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (458752) (-851968) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_57 t_62
private theorem c_63 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (458752) (-851968) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := .splitX2 t_48 t_63
private theorem c_64 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (458752) (-851968) (65536) (65536) t_64 = true := combine_splitX2 (by decide) c_48 c_63
private def t_65 : TwoVarTree := .splitX3 t_47 t_64
private theorem c_65 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (393216) (-851968) (131072) (65536) t_65 = true := combine_splitX3 (by decide) c_47 c_64
private def t_66 : TwoVarTree := .splitY3 t_46 t_65
private theorem c_66 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (393216) (-917504) (131072) (131072) t_66 = true := combine_splitY3 (by decide) c_46 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree false (-1015808) (491520) (32768) (32768) (327680) (-983040) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨144,-22⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨160,-22⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨144,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨152,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_68 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (327680) (-983040) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_69 : checkTwoVarTree false (-950272) (507904) (32768) (16384) (327680) (-983040) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree false (-950272) (491520) (32768) (32768) (327680) (-983040) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitX2 t_67 t_70
private theorem c_71 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (327680) (-983040) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) (.splitY3 .skip (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))))))
private theorem c_72 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (458752) (-983040) (65536) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (393216) (-983040) (131072) (65536) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_74 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (327680) (-851968) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .skip
private theorem c_75 : checkTwoVarTree false (-1015808) (491520) (32768) (32768) (458752) (-851968) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))
private theorem c_76 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (458752) (-851968) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) .skip)) (.splitX2 .skip (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_77 : checkTwoVarTree false (-950272) (507904) (32768) (16384) (458752) (-851968) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-950272) (491520) (32768) (32768) (458752) (-851968) (65536) (65536) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (458752) (-851968) (65536) (65536) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX3 t_74 t_79
private theorem c_80 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (393216) (-851968) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := .splitY3 t_73 t_80
private theorem c_81 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (393216) (-917504) (131072) (131072) t_81 = true := combine_splitY3 (by decide) c_73 c_80
private def t_82 : TwoVarTree := .splitY2 t_66 t_81
private theorem c_82 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (393216) (-917504) (131072) (131072) t_82 = true := combine_splitY2 (by decide) c_66 c_81

def s2_tree_28 : TwoVarTree := t_82
theorem s2_cert_28 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (393216) (-917504) (131072) (131072) s2_tree_28 = true := c_82

end DualSmale
