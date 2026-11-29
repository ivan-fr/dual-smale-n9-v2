import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-13⟩ 7)
private theorem c_0 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (32768) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨30,-119⟩ ⟨144,32⟩ 3) (.leaf ⟨0,0⟩ ⟨31,-90⟩ ⟨128,0⟩ 3))))
private theorem c_1 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (16384) (933888) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨3,7⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨3,7⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,128⟩ 3))) (.leaf ⟨0,0⟩ ⟨26,-59⟩ ⟨128,0⟩ 4)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨3,64⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-96⟩ ⟨144,0⟩ 2) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨35,123⟩ 2)) .skip)))))
private theorem c_2 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (49152) (933888) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (32768) (933888) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-13⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨-1,-4⟩ ⟨122,-16⟩ 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨2,-65⟩ ⟨136,8⟩ 5) (.leaf ⟨1,3⟩ ⟨-1,-8⟩ ⟨162,16⟩ 3)) (.leafQ3 5)))))
private theorem c_4 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (32768) (933888) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (32768) (933888) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (32768) (933888) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-7⟩ ⟨144,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,-8⟩ ⟨156,16⟩ 6))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-7⟩ ⟨152,0⟩ 5) (.splitX2 .skip (.splitX3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨118,-16⟩ 3) (.leaf ⟨1,1⟩ ⟨-2,-9⟩ ⟨166,0⟩ 4)))))
private theorem c_7 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (16384) (966656) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨164,16⟩ 4)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-5⟩ ⟨166,14⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨166,4⟩ 3)) (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨180,16⟩ 6))))
private theorem c_8 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (49152) (966656) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (32768) (966656) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨2,3⟩ ⟨0,-2⟩ ⟨194,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨118,-6⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨162,-6⟩ 6) (.leafQ3 4)))
private theorem c_10 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (32768) (966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (32768) (966656) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨5,-66⟩ ⟨128,0⟩ 4)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨5,-64⟩ ⟨128,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨128,-8⟩ 4)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,-8⟩ 4))))
private theorem c_12 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (16384) (966656) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-7⟩ ⟨170,16⟩ 4)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨160,18⟩ 4))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨3,7⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨158,-6⟩ 3))) (.leaf ⟨3,5⟩ ⟨0,-3⟩ ⟨174,-12⟩ 4)))
private theorem c_13 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (49152) (966656) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (32768) (966656) (32768) (16384) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨168,24⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨146,10⟩ 5)) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨208,70⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨158,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨172,8⟩ 6)) (.splitY2 (.leaf ⟨1,1⟩ ⟨-1,-4⟩ ⟨192,-4⟩ 5) (.splitX2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨208,26⟩ 3)))))
private theorem c_15 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (32768) (966656) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (32768) (966656) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (32768) (966656) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitY3 t_6 t_17
private theorem c_18 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (32768) (950272) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_6 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.splitX2 .skip (.leafQ3 3))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 4)) (.leafQ3 5))))
private theorem c_19 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (98304) (933888) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨212,78⟩ 6)))
private theorem c_20 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (98304) (933888) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (98304) (933888) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨13,-47⟩ ⟨64,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨21,-61⟩ ⟨128,0⟩ 3) (.leaf ⟨2,2⟩ ⟨0,-3⟩ ⟨154,-58⟩ 3))) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-4,29⟩ 4)) (.leaf ⟨2,5⟩ ⟨1,-3⟩ ⟨218,-18⟩ 5))))
private theorem c_22 : checkTwoVarTree true (-1015808) (344064) (32768) (16384) (98304) (933888) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨30,-91⟩ ⟨128,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨35,-90⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨28,-95⟩ ⟨128,0⟩ 2)))) (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨14,-29⟩ ⟨64,0⟩ 6)) .skip) (.splitX3 (.leaf ⟨1,4⟩ ⟨0,-6⟩ ⟨206,16⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨25,126⟩ 3)))))
private theorem c_23 : checkTwoVarTree true (-1015808) (376832) (32768) (16384) (98304) (933888) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (98304) (933888) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨2,-1⟩ ⟨154,84⟩ 4)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-12⟩ 2) (.splitY2 (.leaf ⟨2,5⟩ ⟨1,-1⟩ ⟨208,-20⟩ 4) (.leafQ3 5))))
private theorem c_25 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (98304) (933888) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (98304) (933888) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (98304) (933888) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 7) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨192,8⟩ 6))) (.splitY3 (.splitY2 (.leaf ⟨2,5⟩ ⟨1,-3⟩ ⟨218,-20⟩ 4) (.leaf ⟨2,5⟩ ⟨1,-1⟩ ⟨212,-18⟩ 5)) (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨218,16⟩ 5)))
private theorem c_28 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (98304) (966656) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.leafQ3 5) (.leafQ3 3))
private theorem c_29 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (98304) (966656) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (98304) (966656) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.leafQ3 5)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨108,-16⟩ 5))) (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨96,-12⟩ 3) (.leaf ⟨0,0⟩ ⟨20,-63⟩ ⟨128,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨158,-2⟩ 4))))
private theorem c_31 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (81920) (966656) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨170,4⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨158,0⟩ 5)) (.splitY2 (.leafQ3 6) (.splitX2 .skip (.leaf ⟨2,2⟩ ⟨-1,-3⟩ ⟨216,-82⟩ 4))))
private theorem c_32 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (114688) (966656) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (98304) (966656) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨-3,-8⟩ ⟨168,-32⟩ 4))) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.leaf ⟨1,2⟩ ⟨0,-2⟩ ⟨192,-24⟩ 7)))
private theorem c_34 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (98304) (966656) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (98304) (966656) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (98304) (966656) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitY3 t_27 t_36
private theorem c_37 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (98304) (950272) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_27 c_36
private def t_38 : TwoVarTree := .splitX3 t_18 t_37
private theorem c_38 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (65536) (950272) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_18 c_37
private def t_39 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-13⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 4))) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_39 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (32768) (933888) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨154,30⟩ 3) (.leafQ3 3)) (.leafQ3 4)) .skip))
private theorem c_40 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (32768) (966656) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (32768) (950272) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 5) (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨154,36⟩ 5))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨2,-1⟩ ⟨218,90⟩ 5)) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) .skip))))
private theorem c_42 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (98304) (933888) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip))
private theorem c_43 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (98304) (966656) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (98304) (950272) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX3 t_41 t_44
private theorem c_45 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (65536) (950272) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitX2 t_38 t_45
private theorem c_46 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (65536) (950272) (65536) (32768) t_46 = true := combine_splitX2 (by decide) c_38 c_45
private def t_47 : TwoVarTree := .skip
private theorem c_47 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (32768) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨62,-1⟩ ⟨-1,1⟩ ⟨-1,-2⟩ 2) (.splitX2 (.leaf ⟨1,1⟩ ⟨-3,-29⟩ ⟨150,-16⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨132,0⟩ 4))) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨18,143⟩ 3) (.leaf ⟨0,0⟩ ⟨96,12⟩ ⟨-19,157⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨-5,-63⟩ ⟨120,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨130,0⟩ 5))))
private theorem c_48 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (16384) (933888) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨48,2⟩ ⟨-1,90⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨2,-8⟩ ⟨192,58⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨172,20⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨-4,-20⟩ ⟨33,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨-6,-65⟩ ⟨148,0⟩ 8))))
private theorem c_49 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (49152) (933888) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (32768) (933888) (32768) (16384) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨128,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,-16⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨130,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨124,-16⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨146,-8⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨148,-4⟩ 7)))
private theorem c_51 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (16384) (966656) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨154,2⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨-2,-21⟩ ⟨182,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-6⟩ ⟨182,10⟩ 4))) (.leaf ⟨2,3⟩ ⟨0,-1⟩ ⟨146,-18⟩ 5))
private theorem c_52 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (49152) (966656) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (32768) (966656) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (32768) (950272) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitX2 t_47 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (32768) (950272) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_47 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (32768) (950272) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨4,-47⟩ ⟨80,0⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨128,0⟩ 7))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨9,-91⟩ ⟨132,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,-78⟩ ⟨132,-20⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨-3,84⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-14⟩ ⟨166,6⟩ 5))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨94,0⟩ ⟨21,143⟩ 3) (.leaf ⟨0,0⟩ ⟨98,-2⟩ ⟨24,175⟩ 3)))))
private theorem c_57 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (32768) (933888) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨134,-8⟩ 6)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,-2⟩ 7))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,-16⟩ 5)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨64,0⟩ 6)))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,-3⟩ ⟨154,14⟩ 4)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨2,-4⟩ ⟨134,-6⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨130,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-4⟩ ⟨130,-6⟩ 5))))
private theorem c_58 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (32768) (966656) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (32768) (950272) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (32768) (950272) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitY2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (32768) (950272) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (98304) (933888) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-14⟩ 2) (.leaf ⟨0,0⟩ ⟨11,-30⟩ ⟨64,0⟩ 3)) (.splitX3 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨3,-86⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,-16⟩ ⟨32,0⟩ 6)))
private theorem c_63 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (81920) (925696) (16384) (8192) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨-5,-15⟩ ⟨156,-38⟩ 4) (.leafQ3 5)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨48,-8⟩ ⟨9,84⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨5,128⟩ 3)) (.leaf ⟨1,1⟩ ⟨-1,-4⟩ ⟨120,-32⟩ 6)))
private theorem c_64 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (81920) (942080) (16384) (8192) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (81920) (933888) (16384) (16384) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 6) (.leaf ⟨2,5⟩ ⟨1,-3⟩ ⟨214,-18⟩ 3)) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨164,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨2,-49⟩ ⟨64,0⟩ 3) (.leaf ⟨1,2⟩ ⟨-1,-7⟩ ⟨166,0⟩ 5)))
private theorem c_66 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (114688) (925696) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,4⟩ ⟨0,-6⟩ ⟨198,8⟩ 3) (.leaf ⟨1,4⟩ ⟨0,-2⟩ ⟨146,-6⟩ 3)) (.leaf ⟨1,2⟩ ⟨0,-2⟩ ⟨168,-8⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨3,-65⟩ ⟨128,0⟩ 4) (.leafQ3 5)))
private theorem c_67 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (114688) (942080) (16384) (8192) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (114688) (933888) (16384) (16384) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (98304) (933888) (32768) (16384) t_69 = true := combine_splitX3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX2 t_62 t_69
private theorem c_70 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (98304) (933888) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_62 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (98304) (966656) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-2,-65⟩ ⟨128,0⟩ 3) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨102,-16⟩ 3)) (.leafQ3 6)))
private theorem c_72 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (81920) (958464) (16384) (8192) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨-1,-8⟩ ⟨176,-8⟩ 2) (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨176,-12⟩ 2)) (.leafQ3 3)))
private theorem c_73 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (81920) (974848) (16384) (8192) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (81920) (966656) (16384) (16384) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨86,56⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨3,5⟩ ⟨0,-1⟩ ⟨142,-50⟩ 4) (.leaf ⟨1,6⟩ ⟨0,-2⟩ ⟨188,-4⟩ 4)) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨94,46⟩ 4))))
private theorem c_75 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (114688) (966656) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (98304) (966656) (32768) (16384) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_71 t_76
private theorem c_77 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (98304) (966656) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY3 t_70 t_77
private theorem c_78 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (98304) (950272) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_70 c_77
private def t_79 : TwoVarTree := .skip
private theorem c_79 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (98304) (950272) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨-2,0⟩ ⟨90,0⟩ ⟨-5,186⟩ 7) (.leaf ⟨0,0⟩ ⟨-1,-65⟩ ⟨144,0⟩ 5))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-39⟩ ⟨62,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨4,-79⟩ ⟨148,-2⟩ 4))))
private theorem c_80 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (81920) (933888) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨7,-65⟩ ⟨128,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨3,-36⟩ ⟨84,14⟩ 3) (.leaf ⟨1,6⟩ ⟨0,-2⟩ ⟨190,0⟩ 4)))) (.splitX2 .skip (.splitY3 (.leaf ⟨1,2⟩ ⟨-3,-27⟩ ⟨166,-16⟩ 6) (.leaf ⟨0,0⟩ ⟨-6,-65⟩ ⟨136,-16⟩ 4))))
private theorem c_81 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (114688) (933888) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (98304) (933888) (32768) (16384) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨156,-14⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨3,-64⟩ ⟨140,12⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨184,0⟩ 5) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨4,-8⟩ ⟨156,16⟩ 2) (.leaf ⟨1,0⟩ ⟨1,-8⟩ ⟨160,-32⟩ 2)))))
private theorem c_83 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (81920) (966656) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 7)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨-7,-24⟩ ⟨176,-48⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨1,-7⟩ ⟨150,10⟩ 3)) (.splitX2 .skip (.splitX3 (.leaf ⟨3,7⟩ ⟨0,-1⟩ ⟨184,-48⟩ 7) (.leaf ⟨0,2⟩ ⟨0,-1⟩ ⟨86,13⟩ 3)))))
private theorem c_84 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (114688) (966656) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (98304) (966656) (32768) (16384) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY3 t_82 t_85
private theorem c_86 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (98304) (950272) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitX2 t_79 t_86
private theorem c_87 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (98304) (950272) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_79 c_86
private def t_88 : TwoVarTree := .splitY2 t_78 t_87
private theorem c_88 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (98304) (950272) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_78 c_87
private def t_89 : TwoVarTree := .splitX3 t_61 t_88
private theorem c_89 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (65536) (950272) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_61 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨62,-1⟩ ⟨0,1⟩ ⟨-1,-3⟩ 2) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨126,-6⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨128,-12⟩ 5) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨132,-2⟩ 6)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 5) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨200,46⟩ 5))))
private theorem c_90 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (32768) (933888) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 5))
private theorem c_91 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (32768) (933888) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (32768) (933888) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨130,-10⟩ 6) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨132,0⟩ 8)) (.splitX2 (.leaf ⟨1,0⟩ ⟨4,-8⟩ ⟨134,-2⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨126,0⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨134,0⟩ 3)))))
private theorem c_93 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (16384) (933888) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-14⟩ 4) (.splitX3 (.leaf ⟨1,3⟩ ⟨1,-3⟩ ⟨196,22⟩ 4) (.leafQ3 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨-3,-63⟩ ⟨128,-8⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨142,-6⟩ 5)))
private theorem c_94 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (49152) (925696) (16384) (8192) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨134,-6⟩ 3) (.leaf ⟨3,8⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨206,76⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨134,-6⟩ 6))
private theorem c_95 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (49152) (942080) (16384) (8192) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (49152) (933888) (16384) (16384) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX3 t_93 t_96
private theorem c_97 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (32768) (933888) (32768) (16384) t_97 = true := combine_splitX3 (by decide) c_93 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨202,40⟩ 7)) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨200,-8⟩ 6) (.leafQ3 4))) (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨134,-6⟩ 6) (.leafQ3 2))) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨218,50⟩ 6)))
private theorem c_98 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (32768) (933888) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (32768) (933888) (32768) (16384) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY2 t_92 t_99
private theorem c_100 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (32768) (933888) (32768) (16384) t_100 = true := combine_splitY2 (by decide) c_92 c_99
private def t_101 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨130,-6⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨142,-16⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨146,-8⟩ 5))) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨154,-6⟩ 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨162,-14⟩ 5)) (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨188,6⟩ 4)))
private theorem c_101 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (32768) (966656) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 3))
private theorem c_102 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (32768) (966656) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (32768) (966656) (32768) (16384) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨144,-12⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨146,-4⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨148,-8⟩ 5) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨150,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨158,-18⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨160,-10⟩ 5)) (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨194,-14⟩ 4)))
private theorem c_104 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (16384) (966656) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨2,-1⟩ ⟨212,64⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨134,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨218,68⟩ 3))) (.leaf ⟨1,0⟩ ⟨3,-9⟩ ⟨172,48⟩ 7))
private theorem c_105 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (49152) (966656) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (32768) (966656) (32768) (16384) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX3 (.leafQ3 6) (.leafQ3 5))
private theorem c_107 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (32768) (966656) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (32768) (966656) (32768) (16384) t_108 = true := combine_splitX2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitY2 t_103 t_108
private theorem c_109 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (32768) (966656) (32768) (16384) t_109 = true := combine_splitY2 (by decide) c_103 c_108
private def t_110 : TwoVarTree := .splitY3 t_100 t_109
private theorem c_110 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (32768) (950272) (32768) (32768) t_110 = true := combine_splitY3 (by decide) c_100 c_109
private def t_111 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-12⟩ 2) (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨200,4⟩ 7))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.leafQ3 4))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_111 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (98304) (933888) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨3,-50⟩ ⟨128,0⟩ 3) (.leaf ⟨1,3⟩ ⟨-1,-8⟩ ⟨160,0⟩ 3)) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨3,-64⟩ ⟨142,2⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨5,-40⟩ ⟨120,8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-20⟩ ⟨64,2⟩ 4))))
private theorem c_112 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (81920) (925696) (16384) (8192) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-20⟩ ⟨60,4⟩ 4) (.leaf ⟨0,0⟩ ⟨-1,-41⟩ ⟨126,12⟩ 4)) (.leaf ⟨1,1⟩ ⟨-1,-8⟩ ⟨190,-16⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-7⟩ ⟨168,0⟩ 4) (.leafQ3 4)))
private theorem c_113 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (81920) (942080) (16384) (8192) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (81920) (933888) (16384) (16384) t_114 = true := combine_splitY3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨3,-20⟩ ⟨64,0⟩ 4) (.leaf ⟨1,6⟩ ⟨0,-2⟩ ⟨180,-2⟩ 4)) (.leaf ⟨0,1⟩ ⟨0,-2⟩ ⟨62,18⟩ 7)) (.splitX2 (.leaf ⟨0,1⟩ ⟨6,-39⟩ ⟨136,40⟩ 7) (.leaf ⟨1,1⟩ ⟨2,-7⟩ ⟨202,32⟩ 4))) (.splitY2 (.leafQ3 7) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨194,74⟩ 5)))
private theorem c_115 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (114688) (933888) (16384) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX3 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (98304) (933888) (32768) (16384) t_116 = true := combine_splitX3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨208,4⟩ 6) (.leafQ3 4)) (.leafQ3 4)) (.splitY3 (.leaf ⟨0,4⟩ ⟨0,-3⟩ ⟨202,58⟩ 8) (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨154,36⟩ 6)))
private theorem c_117 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (98304) (933888) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (98304) (933888) (32768) (16384) t_118 = true := combine_splitX2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitY2 t_111 t_118
private theorem c_119 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (98304) (933888) (32768) (16384) t_119 = true := combine_splitY2 (by decide) c_111 c_118
private def t_120 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,2⟩ ⟨0,-2⟩ ⟨182,6⟩ 4)) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨170,84⟩ 5)))
private theorem c_120 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (98304) (966656) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨204,16⟩ 5) (.splitX2 (.leaf ⟨3,8⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨204,16⟩ 4))) (.splitY2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨208,4⟩ 4)))
private theorem c_121 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (81920) (966656) (16384) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 4) (.leafQ3 2))) (.leafQ3 5))
private theorem c_122 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (114688) (966656) (16384) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (98304) (966656) (32768) (16384) t_123 = true := combine_splitX3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitX3 (.leafQ3 4) (.leafQ3 3))
private theorem c_124 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (98304) (966656) (32768) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitX2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (98304) (966656) (32768) (16384) t_125 = true := combine_splitX2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitY2 t_120 t_125
private theorem c_126 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (98304) (966656) (32768) (16384) t_126 = true := combine_splitY2 (by decide) c_120 c_125
private def t_127 : TwoVarTree := .splitY3 t_119 t_126
private theorem c_127 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (98304) (950272) (32768) (32768) t_127 = true := combine_splitY3 (by decide) c_119 c_126
private def t_128 : TwoVarTree := .splitX3 t_110 t_127
private theorem c_128 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (65536) (950272) (65536) (32768) t_128 = true := combine_splitX3 (by decide) c_110 c_127
private def t_129 : TwoVarTree := .splitX2 t_89 t_128
private theorem c_129 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (65536) (950272) (65536) (32768) t_129 = true := combine_splitX2 (by decide) c_89 c_128
private def t_130 : TwoVarTree := .splitY2 t_46 t_129
private theorem c_130 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (65536) (950272) (65536) (32768) t_130 = true := combine_splitY2 (by decide) c_46 c_129

def s3_tree_24 : TwoVarTree := t_130
theorem s3_cert_24 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (65536) (950272) (65536) (32768) s3_tree_24 = true := c_130

end DualSmale
