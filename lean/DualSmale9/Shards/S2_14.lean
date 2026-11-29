import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-1015808) (425984) (32768) (32768) (196608) (-983040) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-4⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,8⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨144,-16⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨160,-18⟩ ⟨0,0⟩ 3)))
private theorem c_1 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (163840) (-1015808) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨154,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨176,-16⟩ 4))) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨174,-16⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4))))
private theorem c_2 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (163840) (-1032192) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-4⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨108,8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨112,8⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,8⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨104,8⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨108,10⟩ ⟨0,0⟩ 3))))
private theorem c_3 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (163840) (-999424) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (163840) (-1015808) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨180,-32⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨172,-16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨160,-16⟩ 5))) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4))))
private theorem c_5 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (163840) (-1032192) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨122,14⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨114,-8⟩ ⟨0,0⟩ 4)))
private theorem c_6 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (163840) (-999424) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (163840) (-1015808) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (163840) (-1015808) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX2 t_1 t_8
private theorem c_9 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (163840) (-1015808) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,12⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-10⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,22⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-8⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨140,8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_10 : checkTwoVarTree false (-966656) (409600) (16384) (16384) (229376) (-1015808) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨192,-8⟩ 6) .skip)) (.splitY3 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,16⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,20⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_11 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (229376) (-1032192) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-12⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨110,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨104,16⟩ ⟨0,0⟩ 5))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨110,12⟩ ⟨0,0⟩ 6) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨104,10⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨128,-28⟩ ⟨-1,0⟩ 7))))
private theorem c_12 : checkTwoVarTree false (-933888) (401408) (16384) (8192) (229376) (-999424) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨112,16⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,12⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨104,16⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨110,24⟩ ⟨0,0⟩ 4))))
private theorem c_13 : checkTwoVarTree false (-933888) (417792) (16384) (8192) (229376) (-999424) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (229376) (-999424) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_11 t_14
private theorem c_15 : checkTwoVarTree false (-933888) (409600) (16384) (16384) (229376) (-1015808) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX2 t_10 t_15
private theorem c_16 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (229376) (-1015808) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitX3 t_9 t_16
private theorem c_17 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (196608) (-1015808) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_9 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨-1,0⟩ ⟨144,-18⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨138,8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,-8⟩ ⟨0,0⟩ 7)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,0⟩ ⟨144,-24⟩ ⟨0,0⟩ 7))))
private theorem c_18 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (196608) (-950272) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-950272) (409600) (32768) (16384) (196608) (-983040) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨160,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨172,-52⟩ ⟨0,0⟩ 4))
private theorem c_20 : checkTwoVarTree false (-966656) (442368) (16384) (16384) (163840) (-1015808) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-12⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨120,38⟩ ⟨0,0⟩ 7))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-14⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨114,-10⟩ ⟨0,0⟩ 8)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))
private theorem c_21 : checkTwoVarTree false (-933888) (434176) (16384) (8192) (163840) (-1015808) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨146,-22⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-18⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-28⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨130,12⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨152,-20⟩ ⟨0,0⟩ 8))
private theorem c_22 : checkTwoVarTree false (-933888) (450560) (16384) (8192) (163840) (-1015808) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-933888) (442368) (16384) (16384) (163840) (-1015808) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (163840) (-1015808) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)
private theorem c_25 : checkTwoVarTree false (-966656) (442368) (16384) (16384) (229376) (-1015808) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-16⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,20⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨128,12⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨140,20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨122,14⟩ ⟨0,0⟩ 5))))
private theorem c_26 : checkTwoVarTree false (-933888) (434176) (16384) (8192) (229376) (-1015808) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨146,14⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,0⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,18⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨144,14⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))
private theorem c_27 : checkTwoVarTree false (-933888) (450560) (16384) (8192) (229376) (-1015808) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-933888) (442368) (16384) (16384) (229376) (-1015808) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (229376) (-1015808) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitX3 t_24 t_29
private theorem c_30 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (196608) (-1015808) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.splitX2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_31 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (196608) (-950272) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree false (-950272) (442368) (32768) (16384) (196608) (-983040) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_19 t_32
private theorem c_33 : checkTwoVarTree false (-950272) (425984) (32768) (32768) (196608) (-983040) (65536) (65536) t_33 = true := combine_splitY2 (by decide) c_19 c_32
private def t_34 : TwoVarTree := .splitX2 t_0 t_33
private theorem c_34 : checkTwoVarTree false (-983040) (425984) (65536) (32768) (196608) (-983040) (65536) (65536) t_34 = true := combine_splitX2 (by decide) c_0 c_33
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree false (-1015808) (491520) (32768) (32768) (196608) (-983040) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨162,12⟩ ⟨0,0⟩ 5))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨160,-22⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.splitY2 (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_36 : checkTwoVarTree false (-950272) (475136) (32768) (16384) (196608) (-983040) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨182,-14⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip))))
private theorem c_37 : checkTwoVarTree false (-950272) (507904) (32768) (16384) (196608) (-983040) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-950272) (491520) (32768) (32768) (196608) (-983040) (65536) (65536) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_35 t_38
private theorem c_39 : checkTwoVarTree false (-983040) (491520) (65536) (32768) (196608) (-983040) (65536) (65536) t_39 = true := combine_splitX2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY2 t_34 t_39
private theorem c_40 : checkTwoVarTree false (-983040) (458752) (65536) (65536) (196608) (-983040) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_34 c_39
private def t_41 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨120,-12⟩ ⟨0,0⟩ 4)) .skip)) .skip))) .skip) .skip)
private theorem c_41 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (163840) (-1032192) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨154,-16⟩ 6) .skip) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-16⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-6⟩ ⟨0,0⟩ 4))) .skip)) (.splitY3 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-18⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨132,-12⟩ ⟨0,0⟩ 3) .skip)) .skip)))
private theorem c_42 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (163840) (-1032192) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,34⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-14⟩ ⟨0,0⟩ 3))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-2⟩ ⟨0,0⟩ 4) .skip) .skip)))
private theorem c_43 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (163840) (-1032192) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (163840) (-1032192) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (163840) (-1032192) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (163840) (-1032192) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_41 t_46
private theorem c_47 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (163840) (-1032192) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,-16⟩ 4)) (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨160,-16⟩ 4))) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-4⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-20⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨116,8⟩ ⟨0,0⟩ 3)))) .skip))
private theorem c_48 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (147456) (-1007616) (16384) (8192) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨154,-16⟩ 8) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨122,14⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,12⟩ 4))) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨134,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨116,-22⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,24⟩ 4)))
private theorem c_49 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (147456) (-991232) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (147456) (-999424) (16384) (16384) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨120,-6⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-16⟩ ⟨0,0⟩ 4) .skip)) .skip))
private theorem c_51 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (180224) (-1007616) (16384) (8192) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨96,40⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-12⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨108,24⟩ ⟨0,0⟩ 6)))) .skip)
private theorem c_52 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (180224) (-991232) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-22⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨112,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨112,-26⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-22⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-16⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.leaf ⟨-1,-1⟩ ⟨136,12⟩ ⟨0,0⟩ 4) .skip)) .skip)))
private theorem c_53 : checkTwoVarTree false (-884736) (442368) (32768) (16384) (180224) (-991232) (16384) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (180224) (-991232) (16384) (8192) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_51 t_54
private theorem c_55 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (180224) (-999424) (16384) (16384) t_55 = true := combine_splitY3 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitX3 t_50 t_55
private theorem c_56 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (163840) (-999424) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (163840) (-999424) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (163840) (-999424) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-26⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,-20⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨118,-10⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨144,16⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_59 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (163840) (-999424) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨112,34⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨124,-4⟩ ⟨0,0⟩ 3))) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-4⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨132,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨110,12⟩ ⟨0,0⟩ 4))))
private theorem c_60 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (147456) (-999424) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨116,10⟩ ⟨0,0⟩ 4) .skip)) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨126,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨120,4⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨120,4⟩ ⟨0,0⟩ 3)))))
private theorem c_61 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (180224) (-999424) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (163840) (-999424) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_59 t_62
private theorem c_63 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (163840) (-999424) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨160,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨178,-26⟩ ⟨0,0⟩ 3))
private theorem c_64 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (163840) (-999424) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-10⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨116,28⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨132,18⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨112,28⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨120,-10⟩ ⟨0,0⟩ 3))))
private theorem c_65 : checkTwoVarTree false (-868352) (499712) (16384) (8192) (163840) (-999424) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨142,-56⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,-42⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-36⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨126,-32⟩ ⟨0,0⟩ 4)))
private theorem c_66 : checkTwoVarTree false (-868352) (516096) (16384) (8192) (163840) (-999424) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (163840) (-999424) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_64 t_67
private theorem c_68 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (163840) (-999424) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := .splitY2 t_63 t_68
private theorem c_69 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (163840) (-999424) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_63 c_68
private def t_70 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨132,-20⟩ ⟨0,1⟩ ⟨1,14⟩ 4)) .skip) (.leaf ⟨130,-26⟩ ⟨0,1⟩ ⟨-1,4⟩ 3)) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨112,-18⟩ ⟨0,0⟩ 3)) .skip)) .skip)))
private theorem c_70 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (163840) (-999424) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (163840) (-999424) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_58 t_71
private theorem c_72 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (163840) (-999424) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_58 c_71
private def t_73 : TwoVarTree := .splitY3 t_47 t_72
private theorem c_73 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (163840) (-1015808) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_47 c_72
private def t_74 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,36⟩ ⟨0,0⟩ 3) .skip) .skip)) .skip) (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨144,-22⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,0⟩ ⟨158,-28⟩ ⟨0,0⟩ 6)) .skip)) .skip))
private theorem c_74 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (229376) (-1032192) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨116,8⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-12⟩ ⟨0,0⟩ 4) .skip)) .skip))
private theorem c_75 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (212992) (-1007616) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨104,12⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨112,-4⟩ ⟨0,0⟩ 4) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,125⟩ 4)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-16⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨112,-12⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨132,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨116,8⟩ ⟨0,0⟩ 4))) .skip))
private theorem c_76 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (212992) (-991232) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (212992) (-999424) (16384) (16384) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,0⟩ ⟨114,14⟩ ⟨0,0⟩ 6) .skip)) .skip)) (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨110,24⟩ ⟨0,0⟩ 4)) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-8⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨-1,0⟩ ⟨124,-18⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨138,10⟩ ⟨0,0⟩ 5)))) .skip)))
private theorem c_78 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (245760) (-999424) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (229376) (-999424) (32768) (16384) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .skip
private theorem c_80 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (229376) (-999424) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (229376) (-999424) (32768) (16384) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-12⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨120,-20⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨112,32⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-18⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨112,32⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨120,-16⟩ ⟨0,0⟩ 3)))))
private theorem c_82 : checkTwoVarTree false (-901120) (466944) (16384) (8192) (229376) (-999424) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨142,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨124,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨120,0⟩ ⟨0,0⟩ 4)))
private theorem c_83 : checkTwoVarTree false (-901120) (483328) (16384) (8192) (229376) (-999424) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree false (-901120) (475136) (16384) (16384) (229376) (-999424) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨132,4⟩ ⟨0,0⟩ 4))) .skip) .skip) (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨120,-6⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨112,28⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨108,18⟩ ⟨0,0⟩ 4)) .skip)))
private theorem c_85 : checkTwoVarTree false (-868352) (475136) (16384) (16384) (229376) (-999424) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (229376) (-999424) (32768) (16384) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨144,-30⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,0⟩ ⟨160,-36⟩ ⟨0,0⟩ 5))
private theorem c_87 : checkTwoVarTree false (-901120) (507904) (16384) (16384) (229376) (-999424) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨114,-12⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,18⟩ ⟨0,0⟩ 5) .skip)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨136,-40⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨118,-16⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,-24⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,-12⟩ ⟨-1,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨128,-32⟩ ⟨-1,0⟩ 4)))))
private theorem c_88 : checkTwoVarTree false (-868352) (507904) (16384) (16384) (229376) (-999424) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (229376) (-999424) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY2 t_86 t_89
private theorem c_90 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (229376) (-999424) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (229376) (-999424) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (229376) (-999424) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitY2 t_81 t_92
private theorem c_93 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (229376) (-999424) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_81 c_92
private def t_94 : TwoVarTree := .splitY3 t_74 t_93
private theorem c_94 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (229376) (-1015808) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_74 c_93
private def t_95 : TwoVarTree := .splitX3 t_73 t_94
private theorem c_95 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (196608) (-1015808) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_73 c_94
private def t_96 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.leaf ⟨158,-46⟩ ⟨0,1⟩ ⟨-2,3⟩ 3))
private theorem c_96 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (163840) (-950272) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨8,35⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨104,34⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨102,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨120,-38⟩ ⟨-1,0⟩ 5)))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2))
private theorem c_97 : checkTwoVarTree false (-901120) (401408) (16384) (8192) (229376) (-950272) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,71⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨120,-2⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,0⟩ ⟨104,22⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨112,6⟩ ⟨0,0⟩ 4)))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_98 : checkTwoVarTree false (-901120) (417792) (16384) (8192) (229376) (-950272) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (-901120) (409600) (16384) (16384) (229376) (-950272) (32768) (32768) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,71⟩ 4) (.splitY3 .skip (.leaf ⟨146,-18⟩ ⟨0,1⟩ ⟨2,26⟩ 2))) (.leaf ⟨132,-4⟩ ⟨0,1⟩ ⟨0,4⟩ 2))
private theorem c_100 : checkTwoVarTree false (-868352) (409600) (16384) (16384) (229376) (-950272) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree false (-884736) (409600) (32768) (16384) (229376) (-950272) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,71⟩ 4) (.splitX2 (.leaf ⟨-1,0⟩ ⟨132,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨116,-2⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨136,-24⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨130,14⟩ ⟨0,0⟩ 8)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_102 : checkTwoVarTree false (-901120) (442368) (16384) (16384) (229376) (-950272) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,71⟩ 4) (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨140,42⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,0⟩ ⟨96,-30⟩ ⟨0,0⟩ 8)) .skip)) (.leaf ⟨120,0⟩ ⟨0,1⟩ ⟨-3,4⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨2,9⟩ 5) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,67⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,67⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2)))
private theorem c_103 : checkTwoVarTree false (-868352) (442368) (16384) (16384) (229376) (-950272) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree false (-884736) (442368) (32768) (16384) (229376) (-950272) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY2 t_101 t_104
private theorem c_105 : checkTwoVarTree false (-884736) (425984) (32768) (32768) (229376) (-950272) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_101 c_104
private def t_106 : TwoVarTree := (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_106 : checkTwoVarTree false (-819200) (425984) (32768) (32768) (229376) (-950272) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (229376) (-950272) (32768) (32768) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX3 t_96 t_107
private theorem c_108 : checkTwoVarTree false (-851968) (425984) (65536) (32768) (196608) (-950272) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_96 c_107
private def t_109 : TwoVarTree := (.splitX3 (.leaf ⟨128,-22⟩ ⟨0,1⟩ ⟨-1,3⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨146,12⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,0⟩ ⟨168,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨134,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 5)))
private theorem c_109 : checkTwoVarTree false (-884736) (475136) (32768) (16384) (196608) (-950272) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,-1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨144,-32⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨152,-40⟩ ⟨0,0⟩ 4))))
private theorem c_110 : checkTwoVarTree false (-884736) (507904) (32768) (16384) (196608) (-950272) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree false (-884736) (491520) (32768) (32768) (196608) (-950272) (65536) (32768) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitX3 (.leaf ⟨184,-40⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨168,-40⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨162,-18⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_112 : checkTwoVarTree false (-819200) (491520) (32768) (32768) (196608) (-950272) (65536) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree false (-851968) (491520) (65536) (32768) (196608) (-950272) (65536) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitY2 t_108 t_113
private theorem c_114 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (196608) (-950272) (65536) (32768) t_114 = true := combine_splitY2 (by decide) c_108 c_113
private def t_115 : TwoVarTree := .splitY3 t_95 t_114
private theorem c_115 : checkTwoVarTree false (-851968) (458752) (65536) (65536) (196608) (-983040) (65536) (65536) t_115 = true := combine_splitY3 (by decide) c_95 c_114
private def t_116 : TwoVarTree := .splitX2 t_40 t_115
private theorem c_116 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (196608) (-983040) (65536) (65536) t_116 = true := combine_splitX2 (by decide) c_40 c_115

def s2_tree_14 : TwoVarTree := t_116
theorem s2_cert_14 : checkTwoVarTree false (-917504) (458752) (131072) (65536) (196608) (-983040) (65536) (65536) s2_tree_14 = true := c_116

end DualSmale
