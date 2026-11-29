import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨136,-40⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3))
private theorem c_0 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (163840) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,0⟩ ⟨144,16⟩ 4) (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨114,-18⟩ 6)) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,0⟩ ⟨160,10⟩ 4) (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨144,-32⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨132,16⟩ 5) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨148,16⟩ 5)))
private theorem c_1 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (163840) (966656) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨164,32⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨2,9⟩ ⟨1,-1⟩ ⟨154,-24⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨102,0⟩ 4)) .skip)) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨180,32⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨148,-12⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨128,-6⟩ 3)) .skip))) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨166,16⟩ 7) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨166,32⟩ 6)))
private theorem c_2 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (163840) (966656) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (163840) (966656) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨136,-24⟩ 5) (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨120,0⟩ 5)) (.splitY2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨132,-8⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,-8⟩ 4)))
private theorem c_4 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (147456) (966656) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨68,0⟩ 4) (.leaf ⟨0,5⟩ ⟨1,-1⟩ ⟨94,-8⟩ 4)) (.splitX3 (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨106,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨106,-12⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨76,2⟩ 6) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨100,2⟩ 6)))
private theorem c_5 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (180224) (958464) (16384) (8192) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 6)) (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨128,0⟩ 8))
private theorem c_6 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (180224) (974848) (16384) (8192) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (180224) (966656) (16384) (16384) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (163840) (966656) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨148,-16⟩ 4) .skip) (.splitX2 (.leafQ3 4) (.splitX3 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨144,-2⟩ 5) .skip))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨146,-4⟩ 4) .skip) (.leafQ3 8)))
private theorem c_9 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (147456) (966656) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨118,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨128,-14⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨130,0⟩ 6) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨142,-8⟩ 3)) .skip) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨158,0⟩ 6)))
private theorem c_10 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (180224) (966656) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (163840) (966656) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (163840) (966656) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY2 t_3 t_12
private theorem c_13 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (163840) (966656) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_3 c_12
private def t_14 : TwoVarTree := .splitY3 t_0 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (163840) (950272) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨144,-8⟩ ⟨0,1⟩ ⟨0,-16⟩ 2) (.leaf ⟨27,91⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 3) (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 3) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨130,0⟩ 6))))
private theorem c_15 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (229376) (933888) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,-123⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-121⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7))))
private theorem c_16 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (229376) (933888) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (229376) (933888) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨29,90⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨144,2⟩ 5)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨142,0⟩ 5) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨152,0⟩ 4))))
private theorem c_18 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (229376) (933888) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 3) (.leaf ⟨15,46⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-121⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨156,16⟩ 7) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨170,16⟩ 5))))
private theorem c_19 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (229376) (933888) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (229376) (933888) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (229376) (933888) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨144,2⟩ 8) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨146,16⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨132,0⟩ 5) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨146,0⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨148,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨144,16⟩ 4))))
private theorem c_22 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (229376) (966656) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7) (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨172,24⟩ 5)) .skip) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) .skip))
private theorem c_23 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (229376) (966656) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (229376) (966656) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨142,22⟩ 5) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,16⟩ 4)) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨148,16⟩ 6) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨168,18⟩ 5)))
private theorem c_25 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (229376) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨168,34⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨154,48⟩ 4) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨116,0⟩ 6) .skip))) (.splitY3 (.splitY2 (.leaf ⟨-2,8⟩ ⟨1,0⟩ ⟨184,24⟩ 5) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨174,32⟩ 4)) .skip))
private theorem c_26 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (229376) (966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (229376) (966656) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (229376) (966656) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitY3 t_21 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (229376) (950272) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitX3 t_14 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (196608) (950272) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_14 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) .skip)) .skip) .skip)
private theorem c_31 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (196608) (950272) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (196608) (950272) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX3 (.leaf ⟨128,10⟩ ⟨-1,1⟩ ⟨-3,-6⟩ 2) (.leaf ⟨128,4⟩ ⟨-1,1⟩ ⟨-4,-12⟩ 6))
private theorem c_33 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (163840) (933888) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leafQ3 6) (.splitX3 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨148,0⟩ 4) (.leaf ⟨0,7⟩ ⟨1,-2⟩ ⟨158,-4⟩ 4))) (.splitX2 (.leafQ3 4) (.leafQ3 4))))
private theorem c_34 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (147456) (933888) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,-62⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨134,0⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨138,8⟩ 6)) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨144,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨30,-125⟩ 4))))
private theorem c_35 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (180224) (933888) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (163840) (933888) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (163840) (933888) (32768) (16384) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-13⟩ 2) (.leafQ3 5))
private theorem c_38 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (147456) (933888) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,-1⟩ ⟨132,-28⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,0⟩ ⟨54,4⟩ ⟨0,7⟩ 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨0,5⟩ ⟨1,-2⟩ ⟨102,-8⟩ 7))) (.splitX2 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.leaf ⟨-2,0⟩ ⟨61,-1⟩ ⟨0,8⟩ 2)) (.leafQ3 4)))
private theorem c_39 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (180224) (925696) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.leafQ3 7) (.leafQ3 4))
private theorem c_40 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (180224) (942080) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (180224) (933888) (16384) (16384) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_38 t_41
private theorem c_42 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (163840) (933888) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-4,-13⟩ 2) (.leaf ⟨32,93⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨21,61⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨154,6⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨218,42⟩ 4))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-124⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,16⟩ 8)))
private theorem c_43 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (163840) (933888) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (163840) (933888) (32768) (16384) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_37 t_44
private theorem c_45 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (163840) (933888) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_37 c_44
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 7) (.leafQ3 4)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨122,0⟩ 7) (.leafQ3 5)) (.leafQ3 6)))
private theorem c_46 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (163840) (966656) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨70,6⟩ 5)) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨134,4⟩ 4))
private theorem c_47 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (147456) (966656) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,8⟩ 5) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.leafQ3 4) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 4)))
private theorem c_48 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (180224) (966656) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (163840) (966656) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (163840) (966656) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨162,-12⟩ 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨218,34⟩ 5) (.leafQ3 3)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨168,12⟩ 4) (.leafQ3 4)) (.leafQ3 4))))
private theorem c_51 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (163840) (966656) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (163840) (966656) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_45 t_52
private theorem c_53 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (163840) (950272) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_45 c_52
private def t_54 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,-123⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨78,0⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨76,0⟩ 4)) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨94,0⟩ 3) (.leaf ⟨2,12⟩ ⟨1,-1⟩ ⟨156,-28⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨84,2⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨96,4⟩ 5))))
private theorem c_54 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (212992) (933888) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,-121⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨90,-8⟩ 3) (.leaf ⟨-1,4⟩ ⟨1,0⟩ ⟨146,16⟩ 3)) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨154,16⟩ 3)) (.leaf ⟨1,3⟩ ⟨1,0⟩ ⟨158,-2⟩ 4)))
private theorem c_55 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (245760) (933888) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (229376) (933888) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,7⟩ ⟨1,-1⟩ ⟨134,-8⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨124,0⟩ 6)) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.splitX3 (.leaf ⟨0,5⟩ ⟨1,-2⟩ ⟨146,-12⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨146,0⟩ 3)))))
private theorem c_57 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (212992) (933888) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,-121⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,8⟩ ⟨1,-1⟩ ⟨120,0⟩ 4) (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨146,-28⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨126,0⟩ 4) .skip)) (.splitX2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨144,-16⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨138,0⟩ 6))))
private theorem c_58 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (245760) (933888) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (229376) (933888) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (229376) (933888) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,-123⟩ 2) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨144,-14⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨138,0⟩ 5))) (.splitY3 (.leaf ⟨2,6⟩ ⟨1,-1⟩ ⟨148,-40⟩ 5) (.leaf ⟨0,6⟩ ⟨1,-1⟩ ⟨142,-16⟩ 5)))
private theorem c_61 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (229376) (933888) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-123⟩ 2) (.splitX2 (.leaf ⟨21,61⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨150,-6⟩ 7))) (.splitY2 (.splitX2 (.leaf ⟨10,31⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨21,62⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitX2 (.leafQ3 4) (.leafQ3 7))))
private theorem c_62 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (212992) (933888) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨-1,6⟩ ⟨1,-1⟩ ⟨124,0⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨134,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨0,6⟩ ⟨1,-2⟩ ⟨150,-16⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨130,0⟩ 3)) (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨160,-8⟩ 4) (.leaf ⟨0,8⟩ ⟨1,-2⟩ ⟨112,0⟩ 5)))) (.leaf ⟨2,27⟩ ⟨1,1⟩ ⟨218,14⟩ 4))
private theorem c_63 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (245760) (933888) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (229376) (933888) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (229376) (933888) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitY2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (229376) (933888) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,7⟩ ⟨1,-1⟩ ⟨140,-12⟩ 7) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨152,-16⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨114,0⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨152,-2⟩ 5)))
private theorem c_67 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (212992) (966656) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨100,-8⟩ 6) (.leaf ⟨0,6⟩ ⟨1,-1⟩ ⟨134,-16⟩ 4)) (.splitX2 (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨116,-8⟩ 4) (.leaf ⟨-1,4⟩ ⟨1,-1⟩ ⟨126,-4⟩ 7))) (.leaf ⟨0,5⟩ ⟨1,0⟩ ⟨188,-26⟩ 3))
private theorem c_68 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (245760) (966656) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (229376) (966656) (32768) (16384) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨124,0⟩ 5) .skip) (.splitX2 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨200,-52⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨132,0⟩ 6) .skip))) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨162,0⟩ 5) (.splitX2 (.leafQ3 3) .skip)))
private theorem c_70 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (212992) (966656) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨142,-16⟩ 5) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 4) .skip)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 5) .skip) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨162,0⟩ 5)))
private theorem c_71 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (245760) (966656) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (229376) (966656) (32768) (16384) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (229376) (966656) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,0⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨146,16⟩ 7)) (.splitY3 (.splitY2 (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨122,0⟩ 5) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨150,-66⟩ 3)) (.leaf ⟨2,5⟩ ⟨1,0⟩ ⟨180,-36⟩ 3)))
private theorem c_74 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (229376) (966656) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 5)) (.leafQ3 5)) (.splitY2 (.leafQ3 4) (.leafQ3 3))) (.splitY3 (.leaf ⟨-1,6⟩ ⟨1,-1⟩ ⟨180,0⟩ 5) (.leaf ⟨-2,7⟩ ⟨1,-1⟩ ⟨188,16⟩ 5)))
private theorem c_75 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (229376) (966656) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (229376) (966656) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (229376) (966656) (32768) (16384) t_77 = true := combine_splitY2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := .splitY3 t_66 t_77
private theorem c_78 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (229376) (950272) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_66 c_77
private def t_79 : TwoVarTree := .splitX3 t_53 t_78
private theorem c_79 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (196608) (950272) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_53 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨43,120⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,-31⟩ 3) .skip)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨34,93⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.leafQ3 6))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨154,24⟩ 6) .skip)))) .skip)) .skip)
private theorem c_80 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (163840) (950272) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 3) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,-122⟩ 2) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨118,6⟩ 3) .skip)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨158,0⟩ 5) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨172,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨130,0⟩ 5)) .skip)) .skip)) .skip)) .skip)
private theorem c_81 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (229376) (950272) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (196608) (950272) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (196608) (950272) (65536) (32768) t_83 = true := combine_splitX2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitY2 t_32 t_83
private theorem c_84 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (196608) (950272) (65536) (32768) t_84 = true := combine_splitY2 (by decide) c_32 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,0⟩ ⟨160,32⟩ 4) (.leafQ3 4)) (.leafQ3 5)) (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,16⟩ 4) (.leaf ⟨2,4⟩ ⟨1,-1⟩ ⟨174,-64⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨172,14⟩ 3) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨170,32⟩ 3)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨142,-16⟩ 6)))) .skip)
private theorem c_85 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (163840) (999424) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨120,8⟩ 7)) (.leafQ3 4))) (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip) .skip))
private theorem c_86 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (163840) (999424) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (163840) (999424) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨164,0⟩ 4))) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip))
private theorem c_88 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (163840) (1032192) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (163840) (1015808) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,16⟩ 4) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨160,32⟩ 4)) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨156,16⟩ 6) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨154,32⟩ 5))) .skip)
private theorem c_90 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (229376) (999424) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨158,32⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨108,0⟩ 7)) (.leaf ⟨0,3⟩ ⟨1,0⟩ ⟨216,-56⟩ 6)) (.splitY3 (.leaf ⟨1,5⟩ ⟨1,0⟩ ⟨204,-32⟩ 4) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨184,32⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨158,-26⟩ 4)))) .skip)
private theorem c_91 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (229376) (999424) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (229376) (999424) (32768) (16384) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨218,10⟩ 4) (.splitY3 (.leaf ⟨-2,4⟩ ⟨1,0⟩ ⟨194,64⟩ 3) .skip)) .skip) (.splitX2 (.splitX3 (.leafQ3 8) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 8)) .skip))
private theorem c_93 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (229376) (1032192) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (229376) (1015808) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_89 t_94
private theorem c_95 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (196608) (1015808) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (196608) (1015808) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (196608) (1015808) (65536) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 7)) (.splitX3 (.leafQ3 7) (.splitY3 (.leafQ3 5) .skip))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4))))
private theorem c_98 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (163840) (999424) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨1,0⟩ ⟨216,-72⟩ 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip))
private theorem c_99 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (163840) (1032192) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (163840) (1015808) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,3⟩ ⟨1,0⟩ ⟨198,-22⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨148,0⟩ 6))) (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨206,-72⟩ 3) .skip) .skip))
private theorem c_101 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (229376) (999424) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 6)) (.splitX3 (.splitY3 (.leafQ3 4) .skip) (.splitY3 (.leaf ⟨-2,3⟩ ⟨1,0⟩ ⟨196,74⟩ 3) .skip)))
private theorem c_102 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (229376) (999424) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (229376) (999424) (32768) (16384) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨214,36⟩ 8)) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨212,10⟩ 6) (.leafQ3 3)) .skip))
private theorem c_104 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (229376) (1032192) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (229376) (1015808) (32768) (32768) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitX3 t_100 t_105
private theorem c_106 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (196608) (1015808) (65536) (32768) t_106 = true := combine_splitX3 (by decide) c_100 c_105
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (196608) (1015808) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (196608) (1015808) (65536) (32768) t_108 = true := combine_splitX2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitY2 t_97 t_108
private theorem c_109 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (196608) (1015808) (65536) (32768) t_109 = true := combine_splitY2 (by decide) c_97 c_108
private def t_110 : TwoVarTree := .splitY3 t_84 t_109
private theorem c_110 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (196608) (983040) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_84 c_109

def s3_tree_23 : TwoVarTree := t_110
theorem s3_cert_23 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (196608) (983040) (65536) (65536) s3_tree_23 = true := c_110

end DualSmale
