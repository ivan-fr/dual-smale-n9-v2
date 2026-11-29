import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨124,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨118,10⟩ ⟨-1,1⟩ ⟨0,0⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨88,0⟩ 4) (.leaf ⟨1,0⟩ ⟨-1,-10⟩ ⟨128,4⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨108,0⟩ 3))))) (.leaf ⟨124,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 7)))
private theorem c_0 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-360448) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨108,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨112,8⟩ 4) (.leaf ⟨1,0⟩ ⟨1,-6⟩ ⟨122,8⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,20⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨110,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨110,8⟩ 4) (.leaf ⟨1,0⟩ ⟨2,-12⟩ ⟨148,18⟩ 4)) (.leaf ⟨0,-1⟩ ⟨4,-24⟩ ⟨218,-62⟩ 4))))
private theorem c_1 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-376832) (933888) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨112,-14⟩ ⟨-1,1⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨112,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨1,-8⟩ ⟨132,8⟩ 4) (.leaf ⟨1,0⟩ ⟨2,-12⟩ ⟨128,2⟩ 4)) (.leaf ⟨0,-1⟩ ⟨3,-30⟩ ⟨210,-28⟩ 5))))
private theorem c_2 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-344064) (933888) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-360448) (933888) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨124,28⟩ ⟨-1,1⟩ ⟨0,0⟩ 6) .skip) (.splitY3 (.leaf ⟨92,26⟩ ⟨-1,1⟩ ⟨-2,-2⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip))))
private theorem c_4 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-360448) (933888) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-360448) (933888) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-360448) (933888) (32768) (16384) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨0,-33⟩ ⟨218,-12⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨124,0⟩ 3))) (.splitX2 (.leaf ⟨0,-1⟩ ⟨4,-23⟩ ⟨218,-58⟩ 6) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 3)))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_7 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-376832) (966656) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨1,-24⟩ ⟨202,-46⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨116,0⟩ 5)) (.splitX2 (.leaf ⟨0,-1⟩ ⟨1,-28⟩ ⟨206,-44⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨120,0⟩ 6))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨116,0⟩ 5) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨120,0⟩ 6) .skip)))
private theorem c_8 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-344064) (966656) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-360448) (966656) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (-360448) (966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-360448) (966656) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨0,-35⟩ ⟨218,-38⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,0⟩ 3))) (.splitX2 (.leaf ⟨0,-1⟩ ⟨5,-35⟩ ⟨218,-36⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨148,6⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6))
private theorem c_12 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-376832) (966656) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨7,-32⟩ ⟨202,-14⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,30⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨138,16⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨118,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 3))))
private theorem c_13 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-344064) (958464) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,-1⟩ ⟨4,-28⟩ ⟨218,-48⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨140,0⟩ 4)))
private theorem c_14 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-344064) (974848) (16384) (8192) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-344064) (966656) (16384) (16384) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX3 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-360448) (966656) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-360448) (966656) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-360448) (966656) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_11 t_18
private theorem c_19 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-360448) (966656) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_11 c_18
private def t_20 : TwoVarTree := .splitY3 t_6 t_19
private theorem c_20 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-360448) (950272) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_6 c_19
private def t_21 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨118,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨132,18⟩ ⟨-1,1⟩ ⟨0,0⟩ 6)))
private theorem c_21 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-294912) (933888) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨126,22⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨108,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨150,16⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8))) (.splitY3 (.leaf ⟨112,20⟩ ⟨-1,1⟩ ⟨-1,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8))) .skip)
private theorem c_22 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-294912) (966656) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨110,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨124,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨2,-5⟩ ⟨152,32⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8)))
private theorem c_23 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-311296) (966656) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨108,42⟩ ⟨-1,1⟩ ⟨0,-2⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨138,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6))
private theorem c_24 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-278528) (966656) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-294912) (966656) (32768) (16384) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip))
private theorem c_26 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-294912) (966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-294912) (966656) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY2 t_22 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-294912) (966656) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY3 t_21 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-294912) (950272) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitX3 t_20 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-327680) (950272) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_20 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-327680) (950272) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-327680) (950272) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨11,-45⟩ ⟨208,-28⟩ 5) (.leaf ⟨92,24⟩ ⟨-1,1⟩ ⟨-2,-2⟩ 3)) (.splitX2 (.leaf ⟨0,-1⟩ ⟨15,-60⟩ ⟨218,-2⟩ 4) (.leaf ⟨58,-18⟩ ⟨0,1⟩ ⟨-2,0⟩ 4)))
private theorem c_33 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-376832) (925696) (16384) (8192) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨4,-12⟩ ⟨118,0⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-10⟩ ⟨154,30⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨114,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨116,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨108,0⟩ 5) (.leaf ⟨1,0⟩ ⟨4,-12⟩ ⟨142,16⟩ 3)) (.leaf ⟨0,-1⟩ ⟨8,-31⟩ ⟨218,-44⟩ 4)))
private theorem c_34 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-376832) (942080) (16384) (8192) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-376832) (933888) (16384) (16384) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨4,-12⟩ ⟨138,4⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-12⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,-1⟩ ⟨1,-38⟩ ⟨218,-22⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-12⟩ ⟨132,4⟩ 4) (.leaf ⟨1,0⟩ ⟨2,-6⟩ ⟨124,2⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))))
private theorem c_36 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-344064) (933888) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-360448) (933888) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨102,34⟩ ⟨-1,1⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨120,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,18⟩ 3)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨4,-5⟩ ⟨166,8⟩ 3)) .skip))) (.splitY3 (.leaf ⟨110,28⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,10⟩ 7) .skip))))
private theorem c_38 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-360448) (933888) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-360448) (933888) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨18,-51⟩ ⟨214,-32⟩ 4) (.leaf ⟨0,-1⟩ ⟨11,-37⟩ ⟨218,-46⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨0,-1⟩ ⟨23,-58⟩ ⟨218,-30⟩ 2) (.leaf ⟨1,0⟩ ⟨13,-19⟩ ⟨136,18⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨7,-11⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨6,-12⟩ ⟨126,0⟩ 3))))
private theorem c_40 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-376832) (925696) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨116,0⟩ 4) (.leaf ⟨1,0⟩ ⟨6,-16⟩ ⟨148,16⟩ 3)) (.leaf ⟨0,-1⟩ ⟨11,-35⟩ ⟨218,-34⟩ 3)) (.splitX2 (.leaf ⟨0,-1⟩ ⟨20,-56⟩ ⟨218,-18⟩ 3) (.leaf ⟨0,-1⟩ ⟨13,-34⟩ ⟨218,-50⟩ 3)))
private theorem c_41 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-376832) (942080) (16384) (8192) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-376832) (933888) (16384) (16384) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨6,-45⟩ ⟨212,-60⟩ 4) (.leaf ⟨0,-1⟩ ⟨4,-39⟩ ⟨218,-46⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨0,-1⟩ ⟨8,-53⟩ ⟨218,-64⟩ 2) (.leaf ⟨1,0⟩ ⟨7,-10⟩ ⟨144,12⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨168,20⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨138,0⟩ 4)))))
private theorem c_43 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-344064) (933888) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-360448) (933888) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip)))
private theorem c_45 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-376832) (933888) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 (.leaf ⟨0,-1⟩ ⟨6,-25⟩ ⟨218,-88⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip)))
private theorem c_46 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-344064) (933888) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-360448) (933888) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-360448) (933888) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY2 t_39 t_48
private theorem c_49 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-360448) (933888) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_39 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨5,-39⟩ ⟨218,-38⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨142,0⟩ 3))) (.splitX2 (.leaf ⟨0,-1⟩ ⟨7,-54⟩ ⟨218,-2⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨142,0⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_50 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-376832) (966656) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨122,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,8⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_51 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-344064) (958464) (16384) (8192) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,14⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨146,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨144,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨138,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,0⟩ 5)))
private theorem c_52 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-344064) (974848) (16384) (8192) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-344064) (966656) (16384) (16384) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-360448) (966656) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-360448) (966656) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-360448) (966656) (32768) (16384) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-13⟩ ⟨138,0⟩ 3) (.leaf ⟨1,0⟩ ⟨4,-9⟩ ⟨132,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨140,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨146,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨5,-8⟩ ⟨134,0⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-9⟩ ⟨134,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨146,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨162,8⟩ 3))))
private theorem c_57 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-376832) (958464) (16384) (8192) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)
private theorem c_58 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-376832) (974848) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-376832) (966656) (16384) (16384) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_60 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-344064) (958464) (16384) (8192) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨150,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨142,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨156,0⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))
private theorem c_61 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-344064) (974848) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-344064) (966656) (16384) (16384) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX3 t_59 t_62
private theorem c_63 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-360448) (966656) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip))
private theorem c_64 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-360448) (966656) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-360448) (966656) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_56 t_65
private theorem c_66 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-360448) (966656) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_56 c_65
private def t_67 : TwoVarTree := .splitY3 t_49 t_66
private theorem c_67 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-360448) (950272) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_49 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨58,34⟩ ⟨-1,0⟩ ⟨0,-2⟩ 2) (.splitY2 (.leaf ⟨102,16⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨0,-1⟩ ⟨13,-45⟩ ⟨184,-8⟩ 4) (.leaf ⟨0,-1⟩ ⟨9,-31⟩ ⟨192,-20⟩ 6)))) (.leaf ⟨50,52⟩ ⟨-1,0⟩ ⟨0,-2⟩ 3))
private theorem c_68 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-294912) (933888) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨114,24⟩ ⟨-1,1⟩ ⟨-2,-2⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 4))
private theorem c_69 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-294912) (933888) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-294912) (933888) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨58,-22⟩ ⟨0,1⟩ ⟨-2,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨14,-46⟩ ⟨186,-18⟩ 4) (.leaf ⟨0,-1⟩ ⟨11,-38⟩ ⟨196,-8⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨6,-11⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨7,-12⟩ ⟨132,8⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 3))))) (.leaf ⟨56,-24⟩ ⟨0,1⟩ ⟨-2,0⟩ 5))
private theorem c_71 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-294912) (933888) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨44,54⟩ ⟨-1,0⟩ ⟨0,-2⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨142,0⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.leaf ⟨50,48⟩ ⟨-1,0⟩ ⟨0,-2⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7)))
private theorem c_72 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-294912) (933888) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-294912) (933888) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-294912) (933888) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨118,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨118,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨122,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨120,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 5)))
private theorem c_75 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-311296) (958464) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨146,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨148,0⟩ 4)))
private theorem c_76 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-311296) (974848) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-311296) (966656) (16384) (16384) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨140,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨144,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7))
private theorem c_78 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-278528) (966656) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-294912) (966656) (32768) (16384) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_80 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-294912) (966656) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-294912) (966656) (32768) (16384) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨140,16⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,32⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,8⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨138,0⟩ 7)))
private theorem c_82 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-311296) (958464) (16384) (8192) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨134,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨184,32⟩ 4)))
private theorem c_83 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-311296) (974848) (16384) (8192) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-311296) (966656) (16384) (16384) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,-1⟩ ⟨5,-46⟩ ⟨188,-24⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX2 (.leaf ⟨0,-1⟩ ⟨9,-61⟩ ⟨192,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_85 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-278528) (966656) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-294912) (966656) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_87 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-294912) (966656) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-294912) (966656) (32768) (16384) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_81 t_88
private theorem c_89 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-294912) (966656) (32768) (16384) t_89 = true := combine_splitY2 (by decide) c_81 c_88
private def t_90 : TwoVarTree := .splitY3 t_74 t_89
private theorem c_90 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-294912) (950272) (32768) (32768) t_90 = true := combine_splitY3 (by decide) c_74 c_89
private def t_91 : TwoVarTree := .splitX3 t_67 t_90
private theorem c_91 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-327680) (950272) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_67 c_90
private def t_92 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 6) .skip)) .skip)) .skip))
private theorem c_92 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-327680) (950272) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-327680) (950272) (65536) (32768) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_32 t_93
private theorem c_94 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-327680) (950272) (65536) (32768) t_94 = true := combine_splitY2 (by decide) c_32 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨218,6⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip)) .skip)
private theorem c_95 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-360448) (1015808) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨158,-32⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨150,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨174,-12⟩ 4))) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨168,-16⟩ 4))) .skip)) .skip)
private theorem c_96 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-294912) (1015808) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-327680) (1015808) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-327680) (1015808) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-327680) (1015808) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip)) .skip)
private theorem c_100 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-360448) (1015808) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨174,-16⟩ 4))) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨164,-32⟩ 5))) (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip)))) .skip)
private theorem c_101 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-294912) (1015808) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-327680) (1015808) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .skip
private theorem c_103 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-327680) (1015808) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-327680) (1015808) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY2 t_99 t_104
private theorem c_105 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-327680) (1015808) (65536) (32768) t_105 = true := combine_splitY2 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitY3 t_94 t_105
private theorem c_106 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-327680) (983040) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_94 c_105

def s3_tree_11 : TwoVarTree := t_106
theorem s3_cert_11 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-327680) (983040) (65536) (65536) s3_tree_11 = true := c_106

end DualSmale
