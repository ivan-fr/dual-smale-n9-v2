import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_0 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-98304) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨14,-107⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨2,-6⟩ ⟨140,0⟩ 5))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨11,128⟩ 2) (.leaf ⟨1,0⟩ ⟨4,-15⟩ ⟨144,0⟩ 4)))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨110,-2⟩ ⟨19,127⟩ 3) (.leaf ⟨0,0⟩ ⟨2,-46⟩ ⟨66,3⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,128⟩ 6)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_1 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-98304) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-98304) (933888) (32768) (16384) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨142,-18⟩ 3) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨140,-12⟩ 3))) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨1,-3⟩ ⟨136,-24⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨140,-32⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 8)))
private theorem c_3 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-114688) (966656) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨-1,-7⟩ ⟨110,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨128,-16⟩ 7)) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-7⟩ ⟨136,8⟩ 7)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,1⟩ ⟨0,-12⟩ ⟨120,0⟩ 3) (.leaf ⟨1,1⟩ ⟨-1,-8⟩ ⟨126,0⟩ 3)))))
private theorem c_4 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-81920) (966656) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-98304) (966656) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,-24⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨4,-8⟩ ⟨172,20⟩ 4) (.leaf ⟨1,1⟩ ⟨-1,-8⟩ ⟨124,4⟩ 8))) (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-6⟩ ⟨188,-6⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨160,-24⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨120,0⟩ 5))))
private theorem c_6 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-114688) (966656) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨-1,-3⟩ ⟨122,6⟩ 7) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-6⟩ ⟨142,16⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨128,0⟩ 6))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨138,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨-1,-5⟩ ⟨176,-28⟩ 4)))
private theorem c_7 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-81920) (966656) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-98304) (966656) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-98304) (966656) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨2,-6⟩ ⟨144,-16⟩ 5)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨4,-11⟩ ⟨156,-2⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨7,-14⟩ ⟨170,24⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨-2,-79⟩ ⟨136,8⟩ 4)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,-85⟩ ⟨136,0⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-5⟩ ⟨144,-16⟩ 6) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨64,0⟩ 6)))))
private theorem c_10 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-98304) (966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨64,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨148,-20⟩ 3)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨64,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨4,-9⟩ ⟨178,18⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨64,0⟩ 8) (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨198,22⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨180,18⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨122,4⟩ 6))))
private theorem c_11 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-114688) (966656) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨86,0⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨128,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨114,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨2,-7⟩ ⟨160,-12⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨142,12⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨142,0⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨1,-8⟩ ⟨164,-24⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨132,0⟩ 5))))
private theorem c_12 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-81920) (966656) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-98304) (966656) (32768) (16384) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-98304) (966656) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitY2 t_9 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-98304) (966656) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .splitY3 t_2 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-98304) (950272) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_2 c_15
private def t_17 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_17 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-32768) (933888) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨-1,-7⟩ ⟨110,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨-1,-8⟩ ⟨110,0⟩ 6))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨120,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨128,0⟩ 5)))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨-1,-5⟩ ⟨132,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨1,-6⟩ ⟨154,38⟩ 7)) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨144,2⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨120,0⟩ 8))))
private theorem c_18 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-32768) (966656) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨120,0⟩ 5) (.leaf ⟨1,2⟩ ⟨0,-2⟩ ⟨140,20⟩ 7)) (.splitX2 (.leaf ⟨1,1⟩ ⟨-2,-7⟩ ⟨126,2⟩ 5) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,0⟩ 4) (.leaf ⟨1,2⟩ ⟨-1,-3⟩ ⟨158,20⟩ 6))))
private theorem c_19 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-49152) (966656) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,0⟩ 7) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨140,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨118,-16⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,-18⟩ 7) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨138,-10⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨150,-16⟩ 4))))
private theorem c_20 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-16384) (966656) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-32768) (966656) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-32768) (966656) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-12⟩ ⟨116,0⟩ 6)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨116,0⟩ 5))) (.splitX2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨-2,-20⟩ ⟨124,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨114,0⟩ 7)))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-9⟩ ⟨152,16⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,0⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨-3,-23⟩ ⟨152,0⟩ 5) (.leaf ⟨1,1⟩ ⟨-1,-4⟩ ⟨128,0⟩ 5)))))
private theorem c_23 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-32768) (966656) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨136,8⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨-1,-5⟩ ⟨116,0⟩ 7) (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨128,0⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨132,0⟩ 7) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,0⟩ 4))))
private theorem c_24 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-49152) (966656) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨136,-8⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨-1,-4⟩ ⟨130,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,-2⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨148,-8⟩ 8) (.splitX2 (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨156,-30⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-7⟩ ⟨176,-16⟩ 5))))
private theorem c_25 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-16384) (966656) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-32768) (966656) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-32768) (966656) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY2 t_22 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-32768) (966656) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitY3 t_17 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-32768) (950272) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_17 c_28
private def t_30 : TwoVarTree := .splitX3 t_16 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-65536) (950272) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_16 c_29
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))
private theorem c_31 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-98304) (933888) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨208,8⟩ 5) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨218,6⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨200,72⟩ 5) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨186,10⟩ 3))) .skip)
private theorem c_32 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (-98304) (966656) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 7)) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨154,-26⟩ 4)) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 6)) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨218,6⟩ 5))) .skip)
private theorem c_33 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (-98304) (966656) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-98304) (966656) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-98304) (950272) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8))
private theorem c_36 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-32768) (933888) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨148,-8⟩ 7) (.leafQ3 5)) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨196,8⟩ 5) (.leafQ3 4))) .skip))
private theorem c_37 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-32768) (966656) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-32768) (950272) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-65536) (950272) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitX2 t_30 t_39
private theorem c_40 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-65536) (950272) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_30 c_39
private def t_41 : TwoVarTree := .skip
private theorem c_41 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-98304) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨4,-12⟩ ⟨154,0⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨64,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨88,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_42 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-114688) (933888) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨51,12⟩ ⟨-2,0⟩ ⟨0,-3⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨12,-79⟩ ⟨130,6⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨64,0⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨2,-45⟩ ⟨66,0⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨86,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨88,0⟩ 4)))))
private theorem c_43 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-81920) (933888) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-98304) (933888) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨3,-12⟩ ⟨160,-16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,-15⟩ ⟨184,-32⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6))
private theorem c_45 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-114688) (966656) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨64,0⟩ 8) (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨164,-12⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨2,-77⟩ ⟨136,-12⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨4,-8⟩ ⟨176,-4⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨5,-10⟩ ⟨160,-18⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨182,-2⟩ 4))))
private theorem c_46 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-81920) (966656) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-98304) (966656) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitY3 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-98304) (950272) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitX2 t_41 t_48
private theorem c_49 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-98304) (950272) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_41 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (-98304) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨11,-20⟩ ⟨154,8⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨7,-14⟩ ⟨148,-16⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨112,2⟩ ⟨49,148⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-27⟩ ⟨160,-24⟩ 4)))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨23,-81⟩ ⟨128,4⟩ 3) (.leaf ⟨0,0⟩ ⟨5,-19⟩ ⟨35,1⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨50,141⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-16⟩ ⟨152,-16⟩ 4)))))
private theorem c_51 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-98304) (933888) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨12,-16⟩ ⟨168,36⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_52 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-98304) (966656) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-98304) (950272) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-98304) (950272) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY2 t_49 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-98304) (950272) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-32768) (950272) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.leaf ⟨55,17⟩ ⟨-2,0⟩ ⟨0,-4⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨13,-86⟩ ⟨152,0⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-5⟩ ⟨142,24⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-93⟩ ⟨144,4⟩ 3) (.leaf ⟨1,1⟩ ⟨4,-10⟩ ⟨152,32⟩ 5))))
private theorem c_57 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-49152) (933888) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨62,6⟩ ⟨-2,1⟩ ⟨-2,-4⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨2,-24⟩ ⟨148,0⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-5⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨48,7⟩ ⟨-8,72⟩ 3) (.leaf ⟨0,0⟩ ⟨-8,-63⟩ ⟨132,-24⟩ 6))))
private theorem c_58 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-16384) (933888) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-32768) (933888) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨4,-9⟩ ⟨154,32⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨128,0⟩ 6)) (.splitX2 (.leaf ⟨1,1⟩ ⟨2,-8⟩ ⟨132,12⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨122,0⟩ 8))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨138,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨2,-15⟩ ⟨188,-24⟩ 7)))
private theorem c_60 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-49152) (966656) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-16⟩ ⟨32,2⟩ 5) (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-8⟩ ⟨122,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,-4⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨7,-78⟩ ⟨144,2⟩ 4) (.leaf ⟨1,1⟩ ⟨3,-7⟩ ⟨188,46⟩ 4)))
private theorem c_61 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-16384) (958464) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-12⟩ ⟨128,0⟩ 5) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨124,8⟩ 4)) (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨140,8⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨122,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨-9,-64⟩ ⟨136,-16⟩ 5) (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨152,16⟩ 3) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨122,0⟩ 4))))
private theorem c_62 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-16384) (974848) (16384) (8192) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-16384) (966656) (16384) (16384) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-32768) (966656) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitY3 t_59 t_64
private theorem c_65 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-32768) (950272) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .splitX2 t_56 t_65
private theorem c_66 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-32768) (950272) (32768) (32768) t_66 = true := combine_splitX2 (by decide) c_56 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (-32768) (950272) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨27,-76⟩ ⟨128,24⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-31⟩ ⟨58,-10⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨106,2⟩ ⟨38,139⟩ 3) (.leaf ⟨0,0⟩ ⟨12,-37⟩ ⟨63,7⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨5,-19⟩ ⟨31,4⟩ 3) (.leaf ⟨0,0⟩ ⟨11,-78⟩ ⟨148,-4⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨24,-89⟩ ⟨128,4⟩ 3) (.leaf ⟨0,0⟩ ⟨21,-77⟩ ⟨130,10⟩ 3)))))
private theorem c_68 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-32768) (933888) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,-32⟩ ⟨70,-6⟩ 6)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨5,-62⟩ ⟨120,-2⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨138,0⟩ 6)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7))))
private theorem c_69 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-49152) (966656) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨126,0⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-8⟩ ⟨118,0⟩ 5))) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨2,-6⟩ ⟨128,0⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨7,-7⟩ ⟨168,28⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨-2,-63⟩ ⟨144,-24⟩ 5))))
private theorem c_70 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-16384) (966656) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-32768) (966656) (32768) (16384) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY3 t_68 t_71
private theorem c_72 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (-32768) (950272) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_68 c_71
private def t_73 : TwoVarTree := .splitX2 t_67 t_72
private theorem c_73 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-32768) (950272) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .splitY2 t_66 t_73
private theorem c_74 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-32768) (950272) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_66 c_73
private def t_75 : TwoVarTree := .splitX3 t_55 t_74
private theorem c_75 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-65536) (950272) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_55 c_74
private def t_76 : TwoVarTree := (.splitY3 (.leaf ⟨62,0⟩ ⟨0,1⟩ ⟨-2,-3⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨5,-6⟩ ⟨194,38⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨84,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨102,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨2,-4⟩ ⟨124,0⟩ 6))))
private theorem c_76 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-114688) (933888) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.leaf ⟨62,5⟩ ⟨0,1⟩ ⟨-1,-2⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨184,4⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨7,-7⟩ ⟨172,28⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨126,0⟩ 5))))
private theorem c_77 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-81920) (933888) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-98304) (933888) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨4,-4⟩ ⟨218,14⟩ 5)) (.splitY3 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨218,6⟩ 5)))
private theorem c_79 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (-98304) (933888) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-98304) (933888) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY3 (.leaf ⟨64,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨1,0⟩ ⟨8,-15⟩ ⟨170,-16⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨3,-5⟩ ⟨132,0⟩ 4) (.leaf ⟨1,1⟩ ⟨3,-5⟩ ⟨128,0⟩ 4)))))
private theorem c_81 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-114688) (933888) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.leaf ⟨64,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨1,1⟩ ⟨3,-4⟩ ⟨128,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨64,0⟩ 7)))
private theorem c_82 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-81920) (933888) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-98304) (933888) (32768) (16384) t_83 = true := combine_splitX3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6))))
private theorem c_84 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (-98304) (933888) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-98304) (933888) (32768) (16384) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY2 t_80 t_85
private theorem c_86 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-98304) (933888) (32768) (16384) t_86 = true := combine_splitY2 (by decide) c_80 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨7,-7⟩ ⟨206,60⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨154,-18⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨200,16⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨192,-12⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨4,-6⟩ ⟨214,0⟩ 4))))
private theorem c_87 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-98304) (966656) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 3))
private theorem c_88 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (-98304) (966656) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-98304) (966656) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨3,-11⟩ ⟨136,0⟩ 8) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨140,0⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨2,-11⟩ ⟨180,-32⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨142,0⟩ 6))) (.leaf ⟨1,0⟩ ⟨5,-6⟩ ⟨218,14⟩ 7))
private theorem c_90 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-114688) (966656) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨124,0⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,0⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨4,-12⟩ ⟨140,0⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨144,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨1,-7⟩ ⟨154,-58⟩ 6))
private theorem c_91 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-81920) (966656) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-98304) (966656) (32768) (16384) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX3 (.leafQ3 4) (.leafQ3 6))
private theorem c_93 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (-98304) (966656) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-98304) (966656) (32768) (16384) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_89 t_94
private theorem c_95 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-98304) (966656) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitY3 t_86 t_95
private theorem c_96 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-98304) (950272) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_86 c_95
private def t_97 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨128,0⟩ 5) (.leafQ3 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨122,0⟩ 7) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨140,0⟩ 5))))
private theorem c_97 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-49152) (933888) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.leaf ⟨62,1⟩ ⟨0,1⟩ ⟨-1,-2⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨120,6⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-8⟩ ⟨160,16⟩ 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨136,16⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨104,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨200,44⟩ 4))))
private theorem c_98 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-16384) (933888) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-32768) (933888) (32768) (16384) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 6) (.leaf ⟨1,1⟩ ⟨2,-2⟩ ⟨218,78⟩ 5)) (.splitY3 (.leafQ3 5) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨154,-10⟩ 6)))
private theorem c_100 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (-32768) (933888) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-32768) (933888) (32768) (16384) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY3 (.leaf ⟨64,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨126,0⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨126,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨140,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨9,-63⟩ ⟨148,-4⟩ 8) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨142,0⟩ 6))))
private theorem c_102 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-49152) (933888) (16384) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.leaf ⟨64,-2⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨4,-7⟩ ⟨184,40⟩ 5) (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-4⟩ ⟨132,2⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨122,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨8,-31⟩ ⟨72,8⟩ 6) (.splitX3 (.leaf ⟨0,0⟩ ⟨12,-39⟩ ⟨122,18⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨124,0⟩ 4)))))
private theorem c_103 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-16384) (933888) (16384) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-32768) (933888) (32768) (16384) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨214,28⟩ 5) (.leafQ3 5))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leafQ3 5))))
private theorem c_105 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (-32768) (933888) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-32768) (933888) (32768) (16384) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY2 t_101 t_106
private theorem c_107 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-32768) (933888) (32768) (16384) t_107 = true := combine_splitY2 (by decide) c_101 c_106
private def t_108 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,0⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨208,32⟩ 4)) (.leaf ⟨1,0⟩ ⟨5,-9⟩ ⟨192,50⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨210,6⟩ 4) (.splitX2 (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨202,40⟩ 5) (.leaf ⟨1,0⟩ ⟨2,-3⟩ ⟨218,6⟩ 3))))
private theorem c_108 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-49152) (966656) (16384) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 8) (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨208,44⟩ 6)) (.splitY2 (.leafQ3 4) (.leafQ3 5)))
private theorem c_109 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-16384) (966656) (16384) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (-32768) (966656) (32768) (16384) t_110 = true := combine_splitX3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 3))
private theorem c_111 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (-32768) (966656) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-32768) (966656) (32768) (16384) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨138,0⟩ 8) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨160,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨154,-10⟩ 4))
private theorem c_113 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-49152) (966656) (16384) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨140,8⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨122,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨3,-3⟩ ⟨218,58⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-14⟩ ⟨176,56⟩ 2) (.leaf ⟨1,1⟩ ⟨6,-7⟩ ⟨204,74⟩ 3)) (.leafQ3 6))) (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨196,20⟩ 6))
private theorem c_114 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-16384) (966656) (16384) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (-32768) (966656) (32768) (16384) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX3 (.leafQ3 7) (.leafQ3 7))
private theorem c_116 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (-32768) (966656) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-32768) (966656) (32768) (16384) t_117 = true := combine_splitX2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY2 t_112 t_117
private theorem c_118 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-32768) (966656) (32768) (16384) t_118 = true := combine_splitY2 (by decide) c_112 c_117
private def t_119 : TwoVarTree := .splitY3 t_107 t_118
private theorem c_119 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-32768) (950272) (32768) (32768) t_119 = true := combine_splitY3 (by decide) c_107 c_118
private def t_120 : TwoVarTree := .splitX3 t_96 t_119
private theorem c_120 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-65536) (950272) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_96 c_119
private def t_121 : TwoVarTree := .splitX2 t_75 t_120
private theorem c_121 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-65536) (950272) (65536) (32768) t_121 = true := combine_splitX2 (by decide) c_75 c_120
private def t_122 : TwoVarTree := .splitY2 t_40 t_121
private theorem c_122 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-65536) (950272) (65536) (32768) t_122 = true := combine_splitY2 (by decide) c_40 c_121

def s3_tree_16 : TwoVarTree := t_122
theorem s3_cert_16 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-65536) (950272) (65536) (32768) s3_tree_16 = true := c_122

end DualSmale
