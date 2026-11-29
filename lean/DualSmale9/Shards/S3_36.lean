import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨130,-4⟩ 4)) (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨128,-2⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨136,0⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨1,6⟩ ⟨1,-1⟩ ⟨168,-50⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨108,0⟩ 6)) (.leaf ⟨-1,8⟩ ⟨1,0⟩ ⟨160,36⟩ 3)))
private theorem c_0 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (294912) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨130,8⟩ 4) (.leaf ⟨-1,4⟩ ⟨1,-2⟩ ⟨158,-16⟩ 5)) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨126,16⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨140,0⟩ 6))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨144,8⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨160,16⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨140,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨152,16⟩ 4)))
private theorem c_1 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (278528) (933888) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨-2,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨156,0⟩ 6) (.splitX2 (.leafQ3 4) (.leafQ3 6))))
private theorem c_2 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (311296) (933888) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (294912) (933888) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (294912) (933888) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leafQ3 4)) (.leafQ3 5)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨2,6⟩ ⟨1,-2⟩ ⟨136,-8⟩ 6)) (.leaf ⟨0,6⟩ ⟨1,-2⟩ ⟨150,-16⟩ 5)) (.leafQ3 8)))
private theorem c_5 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (294912) (933888) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-3,6⟩ ⟨1,0⟩ ⟨152,56⟩ 4) (.splitY2 (.leafQ3 5) (.leafQ3 3))) (.splitY3 (.leaf ⟨0,6⟩ ⟨1,-1⟩ ⟨186,-4⟩ 7) (.splitY2 (.leafQ3 7) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨144,14⟩ 3))))
private theorem c_6 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (294912) (933888) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (294912) (933888) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (294912) (933888) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,10⟩ 5) (.leaf ⟨-1,4⟩ ⟨1,-1⟩ ⟨126,4⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨138,8⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨156,10⟩ 8)))
private theorem c_9 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (294912) (966656) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨168,16⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨164,32⟩ 5)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨160,-16⟩ 5) (.leafQ3 4)) (.leafQ3 4)) (.leafQ3 6)))
private theorem c_10 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (294912) (966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (294912) (966656) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 7)) (.splitX3 (.splitY3 (.leaf ⟨1,8⟩ ⟨1,0⟩ ⟨176,-8⟩ 3) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_12 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (294912) (966656) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (294912) (966656) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (294912) (950272) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨2,8⟩ ⟨1,-1⟩ ⟨168,-56⟩ 7) (.splitY2 (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨128,0⟩ 5)) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨124,0⟩ 6))) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨152,16⟩ 4) (.splitY2 (.splitX2 .skip (.leaf ⟨0,7⟩ ⟨1,-1⟩ ⟨148,-8⟩ 6)) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨130,0⟩ 4)))))
private theorem c_15 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (360448) (933888) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨2,6⟩ ⟨1,0⟩ ⟨192,4⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨142,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨164,0⟩ 5)))
private theorem c_16 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (344064) (933888) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨158,40⟩ 3) (.leaf ⟨-1,33⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨154,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨126,0⟩ 6) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨160,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨138,16⟩ 5))))
private theorem c_17 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (376832) (933888) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (360448) (933888) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (360448) (933888) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨124,0⟩ 5) (.leafQ3 7)) (.splitY2 (.leafQ3 4) (.leaf ⟨0,2⟩ ⟨3,-5⟩ ⟨158,6⟩ 7))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨126,0⟩ 4)) (.leafQ3 6)) (.splitY2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨148,0⟩ 4))))
private theorem c_20 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (360448) (933888) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,10⟩ ⟨0,0⟩ ⟨26,-4⟩ 6) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨170,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨128,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨134,2⟩ 3)) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨130,6⟩ 3))
private theorem c_21 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (344064) (933888) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨3,6⟩ ⟨1,0⟩ ⟨134,6⟩ 2) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨162,0⟩ 3) (.leafQ3 4))) (.splitY2 (.leafQ3 8) (.leafQ3 4)))
private theorem c_22 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (376832) (933888) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (360448) (933888) (32768) (16384) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (360448) (933888) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (360448) (933888) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨126,0⟩ 7) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨138,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨150,0⟩ 5)) (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨-1,7⟩ ⟨1,0⟩ ⟨178,48⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)))
private theorem c_26 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (360448) (966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨158,0⟩ 4) .skip) (.leafQ3 5)) (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨212,54⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)))
private theorem c_27 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (360448) (966656) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (360448) (966656) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,7⟩ ⟨1,-1⟩ ⟨182,0⟩ 4) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨202,-8⟩ 4)) (.leafQ3 7)) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨208,18⟩ 3)) (.splitY3 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨182,48⟩ 4))))
private theorem c_29 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (360448) (966656) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (360448) (966656) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (360448) (950272) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitX3 t_14 t_31
private theorem c_32 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (327680) (950272) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_14 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨156,0⟩ 4) (.leaf ⟨-3,9⟩ ⟨1,0⟩ ⟨184,56⟩ 2)) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨178,0⟩ 5) .skip)) (.leaf ⟨-3,6⟩ ⟨1,0⟩ ⟨200,64⟩ 4)) (.splitY3 (.leaf ⟨-1,65⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip)) .skip)
private theorem c_33 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (294912) (933888) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-2,5⟩ ⟨1,0⟩ ⟨168,64⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨186,26⟩ 4) .skip) (.leaf ⟨0,7⟩ ⟨1,0⟩ ⟨176,52⟩ 3))) (.splitY3 (.leaf ⟨-1,66⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨218,24⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨216,26⟩ 6)))) .skip)
private theorem c_34 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (294912) (933888) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (294912) (933888) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip)) .skip))
private theorem c_36 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (294912) (966656) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (294912) (950272) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨208,46⟩ 4)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨172,16⟩ 4) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨156,32⟩ 4) .skip)) (.splitY2 .skip (.leafQ3 5))) (.splitY3 (.leaf ⟨-1,6⟩ ⟨1,0⟩ ⟨202,58⟩ 4) .skip)) .skip)) .skip)
private theorem c_38 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (360448) (950272) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (327680) (950272) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_32 t_39
private theorem c_40 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (327680) (950272) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_32 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitY3 (.splitY2 (.leaf ⟨-1,8⟩ ⟨1,0⟩ ⟨160,38⟩ 3) (.leafQ3 3)) (.leafQ3 4)))) (.splitX2 .skip (.splitX3 (.leafQ3 5) (.leafQ3 6))))
private theorem c_41 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (294912) (933888) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 4))) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_42 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (294912) (966656) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (294912) (950272) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨142,6⟩ 4) (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨184,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨200,4⟩ 4)) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leaf ⟨-2,7⟩ ⟨1,0⟩ ⟨192,56⟩ 3)))) (.splitX2 .skip (.splitX3 (.leafQ3 7) (.leafQ3 6))))
private theorem c_44 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (360448) (933888) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 4))) (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_45 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (360448) (966656) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (360448) (950272) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (327680) (950272) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨-2,3⟩ ⟨2,-3⟩ ⟨194,66⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨144,50⟩ 6)) (.leaf ⟨0,2⟩ ⟨1,-2⟩ ⟨66,22⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨-1,8⟩ ⟨1,0⟩ ⟨168,56⟩ 3) (.leafQ3 4)) (.leafQ3 4))) (.splitX3 (.splitY3 (.leaf ⟨-3,14⟩ ⟨1,0⟩ ⟨166,28⟩ 3) .skip) (.splitY3 (.leaf ⟨0,9⟩ ⟨1,0⟩ ⟨176,56⟩ 4) .skip)))
private theorem c_48 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (294912) (933888) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨126,54⟩ 6) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨140,56⟩ 5)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,4⟩ ⟨0,-1⟩ ⟨142,-38⟩ 4)) (.splitY3 (.leafQ3 4) (.leaf ⟨0,8⟩ ⟨0,-1⟩ ⟨152,-28⟩ 4))))
private theorem c_49 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (294912) (933888) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (294912) (933888) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_51 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (294912) (966656) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (294912) (950272) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨198,40⟩ 6)) (.leafQ3 4)) (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨184,18⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨194,22⟩ 3) (.leafQ3 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨190,38⟩ 4))) .skip)
private theorem c_53 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (360448) (933888) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,15⟩ ⟨0,-1⟩ ⟨152,-68⟩ 6) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨118,-42⟩ 4)) (.splitY3 (.leaf ⟨-1,5⟩ ⟨1,0⟩ ⟨172,68⟩ 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨3,5⟩ ⟨0,-1⟩ ⟨152,-86⟩ 4) (.leaf ⟨1,6⟩ ⟨1,0⟩ ⟨154,40⟩ 3)) (.splitY3 (.leaf ⟨0,7⟩ ⟨1,0⟩ ⟨180,72⟩ 3) .skip)))
private theorem c_54 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (360448) (933888) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (360448) (933888) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip))
private theorem c_56 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (360448) (966656) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (360448) (950272) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (327680) (950272) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := .splitX2 t_47 t_58
private theorem c_59 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (327680) (950272) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_47 c_58
private def t_60 : TwoVarTree := .splitY2 t_40 t_59
private theorem c_60 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (327680) (950272) (65536) (32768) t_60 = true := combine_splitY2 (by decide) c_40 c_59
private def t_61 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.splitX3 (.leafQ3 5) (.leafQ3 5))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨218,46⟩ 5)))) .skip)
private theorem c_61 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (294912) (1015808) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6) .skip)) (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨218,22⟩ 3) (.leafQ3 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨218,90⟩ 7) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨182,86⟩ 3)))) .skip)
private theorem c_62 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (360448) (1015808) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (327680) (1015808) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .skip
private theorem c_64 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (327680) (1015808) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (327680) (1015808) (65536) (32768) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨156,-86⟩ 5))) (.splitX2 .skip (.leafQ3 6))) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨218,-6⟩ 3) (.leaf ⟨2,13⟩ ⟨0,0⟩ ⟨132,0⟩ 8))) (.splitX2 .skip (.leafQ3 4))) .skip))
private theorem c_66 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (327680) (1015808) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.leafQ3 5) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)) .skip))
private theorem c_67 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (327680) (1015808) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (327680) (1015808) (65536) (32768) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (327680) (1015808) (65536) (32768) t_69 = true := combine_splitY2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitY3 t_60 t_69
private theorem c_70 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (327680) (983040) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_60 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨168,16⟩ 5) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨164,36⟩ 3))) (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨170,32⟩ 5)) (.splitY3 (.leaf ⟨0,1⟩ ⟨1,0⟩ ⟨168,18⟩ 6) (.splitY2 (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨172,42⟩ 3) (.leaf ⟨2,2⟩ ⟨1,0⟩ ⟨218,2⟩ 3))))
private theorem c_71 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (425984) (933888) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨4,38⟩ ⟨1,1⟩ ⟨218,4⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5))) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨126,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨130,0⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7)))
private theorem c_72 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (409600) (933888) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨172,48⟩ 7) (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨140,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨112,0⟩ 4)) .skip)) (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨218,42⟩ 3))
private theorem c_73 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (442368) (933888) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (425984) (933888) (32768) (16384) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_71 t_74
private theorem c_75 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (425984) (933888) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨144,-20⟩ 6) (.leaf ⟨1,4⟩ ⟨1,-1⟩ ⟨130,0⟩ 7)) (.leaf ⟨1,7⟩ ⟨1,0⟩ ⟨184,28⟩ 3)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 4)) (.leaf ⟨2,4⟩ ⟨1,0⟩ ⟨216,-14⟩ 3)))
private theorem c_76 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (425984) (933888) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨138,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨164,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨166,0⟩ 5)) (.leaf ⟨2,4⟩ ⟨1,0⟩ ⟨174,6⟩ 3)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5)) (.leaf ⟨5,8⟩ ⟨1,0⟩ ⟨218,-4⟩ 3)))
private theorem c_77 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (425984) (933888) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (425984) (933888) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (425984) (933888) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨192,44⟩ 3) (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨204,16⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6)) (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨218,58⟩ 3) .skip) .skip))
private theorem c_80 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (425984) (966656) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨218,64⟩ 3) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨182,72⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)))
private theorem c_81 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (425984) (966656) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (425984) (966656) (32768) (16384) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY3 t_79 t_82
private theorem c_83 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (425984) (950272) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_79 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨178,36⟩ 4) (.leaf ⟨1,25⟩ ⟨0,0⟩ ⟨112,4⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨202,64⟩ 3) .skip)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨200,56⟩ 4) (.splitX2 (.leafQ3 6) .skip)) .skip) .skip))
private theorem c_84 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (491520) (933888) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨180,44⟩ 3) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨170,14⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨152,0⟩ 4) .skip)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨200,32⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)))
private theorem c_85 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (491520) (933888) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitY2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (491520) (933888) (32768) (16384) t_86 = true := combine_splitY2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .skip
private theorem c_87 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (491520) (966656) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (491520) (950272) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX3 t_83 t_88
private theorem c_89 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (458752) (950272) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_83 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5)) .skip) .skip) .skip)) .skip) .skip)
private theorem c_90 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (458752) (950272) (65536) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (458752) (950272) (65536) (32768) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 7) (.leafQ3 3)) (.splitY3 (.leaf ⟨5,7⟩ ⟨1,0⟩ ⟨204,-28⟩ 3) (.leafQ3 3)))) (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 4))))
private theorem c_92 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (425984) (933888) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨218,30⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨218,-6⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨2,0⟩ ⟨0,-1⟩ ⟨148,-90⟩ 6) (.leafQ3 2))))
private theorem c_93 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (425984) (966656) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (425984) (950272) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨176,64⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨3,4⟩ ⟨1,0⟩ ⟨218,-8⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨218,10⟩ 4)))) .skip)
private theorem c_95 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (491520) (950272) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (458752) (950272) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨1,5⟩ ⟨1,0⟩ ⟨202,36⟩ 3)) (.leafQ3 4)) (.splitY3 (.leaf ⟨3,9⟩ ⟨1,0⟩ ⟨218,34⟩ 3) .skip)) .skip) (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨1,9⟩ ⟨1,0⟩ ⟨204,46⟩ 3) .skip) .skip)))
private theorem c_97 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (933888) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨3,4⟩ ⟨1,0⟩ ⟨218,-12⟩ 4) (.leaf ⟨2,3⟩ ⟨1,0⟩ ⟨218,-6⟩ 2)) .skip))
private theorem c_98 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (966656) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (950272) (32768) (32768) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) .skip) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨212,90⟩ 3)) .skip)) .skip)
private theorem c_100 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (950272) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (458752) (950272) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX2 t_96 t_101
private theorem c_102 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (458752) (950272) (65536) (32768) t_102 = true := combine_splitX2 (by decide) c_96 c_101
private def t_103 : TwoVarTree := .splitY2 t_91 t_102
private theorem c_103 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (458752) (950272) (65536) (32768) t_103 = true := combine_splitY2 (by decide) c_91 c_102
private def t_104 : TwoVarTree := .skip
private theorem c_104 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (458752) (1015808) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (458752) (983040) (65536) (65536) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitX3 t_70 t_105
private theorem c_106 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (393216) (983040) (131072) (65536) t_106 = true := combine_splitX3 (by decide) c_70 c_105
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (393216) (983040) (131072) (65536) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (393216) (983040) (131072) (65536) t_108 = true := combine_splitX2 (by decide) c_106 c_107

def s3_tree_36 : TwoVarTree := t_108
theorem s3_cert_36 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (393216) (983040) (131072) (65536) s3_tree_36 = true := c_108

end DualSmale
