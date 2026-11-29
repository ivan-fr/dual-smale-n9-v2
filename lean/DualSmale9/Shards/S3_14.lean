import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨102,-38⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_0 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-229376) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨112,10⟩ ⟨-1,1⟩ ⟨-2,-1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨146,4⟩ 7)) (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨160,0⟩ 6) .skip) (.leaf ⟨112,-8⟩ ⟨0,1⟩ ⟨0,0⟩ 5)))
private theorem c_1 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-229376) (966656) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨116,34⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨142,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨142,0⟩ 5))) (.splitY3 (.leaf ⟨124,28⟩ ⟨-1,1⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,2⟩ 8))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨162,2⟩ 8) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨146,-20⟩ 7) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨164,-16⟩ 5))))
private theorem c_2 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-229376) (966656) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-229376) (966656) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-229376) (950272) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.leaf ⟨112,-48⟩ ⟨0,1⟩ ⟨0,0⟩ 2)
private theorem c_5 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-163840) (933888) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨90,-40⟩ ⟨0,1⟩ ⟨-2,-2⟩ 2)) (.leaf ⟨118,-6⟩ ⟨0,1⟩ ⟨0,0⟩ 3))
private theorem c_6 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-163840) (966656) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨136,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨156,10⟩ 5)) (.leaf ⟨106,48⟩ ⟨-1,1⟩ ⟨0,-4⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨148,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨1,0⟩ ⟨192,44⟩ 4)) (.leaf ⟨110,-76⟩ ⟨1,1⟩ ⟨-4,0⟩ 3)))
private theorem c_7 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-163840) (966656) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-163840) (966656) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-163840) (950272) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX3 t_4 t_9
private theorem c_10 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-196608) (950272) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_11 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-196608) (950272) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-196608) (950272) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨54,54⟩ ⟨-1,0⟩ ⟨0,-2⟩ 3) (.leaf ⟨122,52⟩ ⟨-1,1⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨44,-24⟩ ⟨0,1⟩ ⟨-1,-1⟩ 5) (.leaf ⟨62,6⟩ ⟨0,1⟩ ⟨-1,-2⟩ 4)))
private theorem c_13 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-229376) (933888) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨140,16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨136,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨136,16⟩ 4) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨136,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_14 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-229376) (966656) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨140,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨142,-16⟩ 5)) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨162,-16⟩ 5)) (.splitY3 (.leaf ⟨90,62⟩ ⟨-1,1⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨156,-32⟩ 7)))
private theorem c_15 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-229376) (966656) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-229376) (966656) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨126,-4⟩ 6) (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨140,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨132,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨152,16⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6))
private theorem c_17 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-245760) (966656) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨126,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))
private theorem c_18 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-212992) (966656) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-229376) (966656) (32768) (16384) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨192,24⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨164,-32⟩ 5) (.leaf ⟨1,0⟩ ⟨1,-1⟩ ⟨156,-32⟩ 5))))
private theorem c_20 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-229376) (966656) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-229376) (966656) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-229376) (966656) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitY3 t_13 t_22
private theorem c_23 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-229376) (950272) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_13 c_22
private def t_24 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)
private theorem c_24 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-163840) (933888) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,-8⟩ 8)) (.splitY3 (.leaf ⟨98,48⟩ ⟨-1,1⟩ ⟨0,-4⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨150,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨146,-16⟩ 5))))
private theorem c_25 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-163840) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨150,-16⟩ 6) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨168,-16⟩ 5)) (.splitY3 (.leaf ⟨106,60⟩ ⟨-1,1⟩ ⟨-2,-4⟩ 3) (.splitY2 (.leafQ3 4) (.leafQ3 5))))
private theorem c_26 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-163840) (966656) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-163840) (966656) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨122,-14⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨142,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,4⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨148,-4⟩ 6)))
private theorem c_28 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-180224) (966656) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨148,8⟩ 7) (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨140,-16⟩ 6)))
private theorem c_29 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-147456) (966656) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-163840) (966656) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,-16⟩ 8) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨168,-16⟩ 5))
private theorem c_31 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-180224) (966656) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,-16⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨162,54⟩ 4)) (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨192,40⟩ 5)) (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨208,20⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨200,24⟩ 4) (.leafQ3 3))))
private theorem c_32 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-147456) (966656) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-163840) (966656) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-163840) (966656) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitY2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-163840) (966656) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := .splitY3 t_24 t_35
private theorem c_36 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-163840) (950272) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_24 c_35
private def t_37 : TwoVarTree := .splitX3 t_23 t_36
private theorem c_37 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-196608) (950272) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_23 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨1,1⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)) .skip) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,6⟩ ⟨0,0⟩ ⟨0,-3⟩ 6)) .skip))
private theorem c_38 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-196608) (950272) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-196608) (950272) (65536) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_12 t_39
private theorem c_40 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-196608) (950272) (65536) (32768) t_40 = true := combine_splitY2 (by decide) c_12 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨162,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨164,-16⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨148,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨162,-16⟩ 4))) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨160,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨162,-16⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,-16⟩ 6) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨162,-20⟩ 5))) .skip))
private theorem c_41 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-229376) (999424) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨180,-32⟩ 4) .skip)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) .skip))
private theorem c_42 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-229376) (1032192) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-229376) (1015808) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨186,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨148,-34⟩ 5) (.leaf ⟨1,1⟩ ⟨1,0⟩ ⟨142,30⟩ 8))) .skip)
private theorem c_44 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-163840) (999424) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨150,-16⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨168,-16⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,-24⟩ 4) (.leafQ3 3)) (.leaf ⟨1,0⟩ ⟨-2,-7⟩ ⟨176,-28⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨150,36⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨140,24⟩ 6)))) (.splitX3 .skip (.leafQ3 4)))
private theorem c_45 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-163840) (999424) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-163840) (999424) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨-1,-4⟩ ⟨204,-28⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨136,0⟩ 4)) (.leafQ3 7)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨164,44⟩ 6) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨218,6⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨-1,-4⟩ ⟨204,-14⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨144,0⟩ 4))) .skip))
private theorem c_47 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-163840) (1032192) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-163840) (1015808) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_43 t_48
private theorem c_49 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-196608) (1015808) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .skip
private theorem c_50 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-196608) (1015808) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-196608) (1015808) (65536) (32768) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨166,-14⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨172,-32⟩ 5) .skip)))
private theorem c_52 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-229376) (999424) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨162,-16⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨214,10⟩ 8) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-1⟩ ⟨180,-32⟩ 6) .skip)))
private theorem c_53 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-229376) (999424) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-229376) (999424) (32768) (16384) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨180,-48⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip))
private theorem c_55 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-229376) (1032192) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-229376) (1015808) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,-16⟩ 6) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨168,-16⟩ 5))
private theorem c_57 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-180224) (999424) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨160,-16⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨120,20⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨168,-16⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨116,16⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨116,2⟩ 7)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨174,-16⟩ 2) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨94,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨116,6⟩ 6))))
private theorem c_58 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-147456) (999424) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-163840) (999424) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨208,18⟩ 4) .skip))
private theorem c_60 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-163840) (999424) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-163840) (999424) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨152,-16⟩ 8) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨168,-16⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨160,-16⟩ 7) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨162,-32⟩ 6)))
private theorem c_62 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-163840) (999424) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨172,-32⟩ 5) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨218,6⟩ 4)) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 6)) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨218,6⟩ 4)))
private theorem c_63 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-163840) (999424) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-163840) (999424) (32768) (16384) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-163840) (999424) (32768) (16384) t_65 = true := combine_splitY2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨174,-32⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨150,0⟩ 5)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨136,16⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨156,26⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,-4⟩ ⟨204,-14⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨144,0⟩ 5))) .skip)
private theorem c_66 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-163840) (1032192) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-6⟩ ⟨172,-46⟩ 6) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨156,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨182,-14⟩ 4) (.leaf ⟨1,0⟩ ⟨0,-5⟩ ⟨198,-32⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨146,0⟩ 5))) .skip)
private theorem c_67 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-163840) (1032192) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-163840) (1032192) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-163840) (1015808) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX3 t_56 t_69
private theorem c_70 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-196608) (1015808) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_56 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-196608) (1015808) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-196608) (1015808) (65536) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_51 t_72
private theorem c_73 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-196608) (1015808) (65536) (32768) t_73 = true := combine_splitY2 (by decide) c_51 c_72
private def t_74 : TwoVarTree := .splitY3 t_40 t_73
private theorem c_74 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-196608) (983040) (65536) (65536) t_74 = true := combine_splitY3 (by decide) c_40 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨120,-60⟩ ⟨0,1⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨108,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨112,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨120,-26⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨112,-14⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))))
private theorem c_75 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-65536) (950272) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_76 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-65536) (950272) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-65536) (950272) (65536) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_78 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-98304) (933888) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨134,-14⟩ 8) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,-18⟩ 5)) (.splitY3 (.leaf ⟨106,40⟩ ⟨-1,1⟩ ⟨-2,-4⟩ 2) (.splitY2 (.leaf ⟨1,1⟩ ⟨2,-3⟩ ⟨174,84⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨122,16⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨120,0⟩ 6)))))
private theorem c_79 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-98304) (966656) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨96,40⟩ ⟨-1,1⟩ ⟨-2,-4⟩ 3) (.leafQ3 6)) (.splitY3 (.leaf ⟨118,-84⟩ ⟨1,1⟩ ⟨0,0⟩ 2) (.leafQ3 4)))
private theorem c_80 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-98304) (966656) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-98304) (966656) (32768) (16384) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨134,-14⟩ 6) (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,-18⟩ 5) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,-18⟩ 5)))
private theorem c_82 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-114688) (966656) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨19,-61⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨2,-10⟩ ⟨136,32⟩ 3)) (.leaf ⟨1,1⟩ ⟨2,-6⟩ ⟨132,16⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨122,-20⟩ 3) (.leaf ⟨0,0⟩ ⟨3,-49⟩ ⟨64,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨0,-6⟩ ⟨130,18⟩ 6)))
private theorem c_83 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-81920) (958464) (16384) (8192) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨122,16⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨-1,-3⟩ ⟨126,8⟩ 3) (.leaf ⟨1,1⟩ ⟨-1,-6⟩ ⟨134,8⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨2,-6⟩ ⟨152,50⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨134,16⟩ 5)))
private theorem c_84 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-81920) (974848) (16384) (8192) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-81920) (966656) (16384) (16384) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_82 t_85
private theorem c_86 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-98304) (966656) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨-3,-8⟩ ⟨176,-24⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨144,-24⟩ 4) (.leaf ⟨1,0⟩ ⟨0,-4⟩ ⟨174,-14⟩ 3))) (.splitY2 (.leafQ3 6) (.leaf ⟨1,0⟩ ⟨0,-4⟩ ⟨184,-8⟩ 4)))
private theorem c_87 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-114688) (966656) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨140,22⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨136,8⟩ 4)) (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨184,64⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨128,0⟩ 7) (.leafQ3 8)))
private theorem c_88 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-81920) (966656) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-98304) (966656) (32768) (16384) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX2 t_86 t_89
private theorem c_90 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-98304) (966656) (32768) (16384) t_90 = true := combine_splitX2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := .splitY2 t_81 t_90
private theorem c_91 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-98304) (966656) (32768) (16384) t_91 = true := combine_splitY2 (by decide) c_81 c_90
private def t_92 : TwoVarTree := .splitY3 t_78 t_91
private theorem c_92 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-98304) (950272) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_78 c_91
private def t_93 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_93 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-32768) (933888) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,1⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨152,16⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨150,20⟩ 5))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨156,16⟩ 6))) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨210,58⟩ 7)) (.leafQ3 4)))
private theorem c_94 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-32768) (966656) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨-1,-2⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-7⟩ ⟨136,24⟩ 3)) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨116,8⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨142,20⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨124,8⟩ 8)))
private theorem c_95 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-49152) (966656) (16384) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨140,16⟩ 6) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨112,0⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨130,0⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨146,8⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨144,0⟩ 4))))
private theorem c_96 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-16384) (966656) (16384) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-32768) (966656) (32768) (16384) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨130,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨140,8⟩ 6)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨138,-2⟩ 8)) (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨158,8⟩ 8) (.leaf ⟨1,0⟩ ⟨-1,-4⟩ ⟨154,-22⟩ 4)))
private theorem c_98 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-32768) (966656) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-32768) (966656) (32768) (16384) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY2 t_94 t_99
private theorem c_100 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-32768) (966656) (32768) (16384) t_100 = true := combine_splitY2 (by decide) c_94 c_99
private def t_101 : TwoVarTree := .splitY3 t_93 t_100
private theorem c_101 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-32768) (950272) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_93 c_100
private def t_102 : TwoVarTree := .splitX3 t_92 t_101
private theorem c_102 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-65536) (950272) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_92 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip))))
private theorem c_103 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-65536) (950272) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-65536) (950272) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY2 t_77 t_104
private theorem c_105 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-65536) (950272) (65536) (32768) t_105 = true := combine_splitY2 (by decide) c_77 c_104
private def t_106 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨2,-3⟩ ⟨198,52⟩ 4) (.leafQ3 4)) (.leafQ3 7)) (.splitX3 .skip (.leafQ3 3)))
private theorem c_106 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-98304) (999424) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨106,8⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨116,12⟩ 7)) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨124,6⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,8⟩ 6))) (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨144,16⟩ 7) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨192,62⟩ 7))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_107 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-98304) (999424) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-98304) (999424) (32768) (16384) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨182,8⟩ 4)) (.leafQ3 4)) .skip))
private theorem c_109 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-98304) (1032192) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-98304) (1015808) (32768) (32768) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_111 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-32768) (999424) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨178,4⟩ 6)) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_112 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-32768) (999424) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-32768) (999424) (32768) (16384) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip))
private theorem c_114 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-32768) (1032192) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-32768) (1015808) (32768) (32768) t_115 = true := combine_splitY3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitX3 t_110 t_115
private theorem c_116 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-65536) (1015808) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_110 c_115
private def t_117 : TwoVarTree := .skip
private theorem c_117 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-65536) (1015808) (65536) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-65536) (1015808) (65536) (32768) t_118 = true := combine_splitX2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-5⟩ ⟨184,20⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,16⟩ 7) (.leaf ⟨1,0⟩ ⟨-1,-7⟩ ⟨182,-32⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨136,8⟩ 7) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-3⟩ ⟨124,6⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨122,0⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨130,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨174,40⟩ 4))))
private theorem c_119 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-98304) (999424) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := (.splitX3 (.leafQ3 6) (.leafQ3 4))
private theorem c_120 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-98304) (999424) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-98304) (999424) (32768) (16384) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨156,-20⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨166,-18⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨112,0⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨164,-20⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨168,24⟩ 4))))
private theorem c_122 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-114688) (999424) (16384) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨-1,-5⟩ ⟨120,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨-1,-4⟩ ⟨118,2⟩ 7) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,0⟩ 5))) (.splitY2 (.leaf ⟨1,1⟩ ⟨1,0⟩ ⟨168,36⟩ 4) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,0⟩ 4))))
private theorem c_123 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-81920) (999424) (16384) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX3 t_122 t_123
private theorem c_124 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-98304) (999424) (32768) (16384) t_124 = true := combine_splitX3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 4)) (.leaf ⟨1,0⟩ ⟨0,-2⟩ ⟨218,6⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨200,40⟩ 6) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨218,14⟩ 4)))
private theorem c_125 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-98304) (999424) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-98304) (999424) (32768) (16384) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_121 t_126
private theorem c_127 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-98304) (999424) (32768) (16384) t_127 = true := combine_splitY2 (by decide) c_121 c_126
private def t_128 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-3⟩ ⟨188,-30⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨176,0⟩ 5)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨146,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨142,-16⟩ 5))) .skip)
private theorem c_128 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-98304) (1032192) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨160,16⟩ 6) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨120,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,0⟩ 4))) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨192,8⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨146,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨148,0⟩ 6)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨146,-16⟩ 7))) .skip)
private theorem c_129 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-98304) (1032192) (32768) (16384) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-98304) (1032192) (32768) (16384) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := .splitY3 t_127 t_130
private theorem c_131 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-98304) (1015808) (32768) (32768) t_131 = true := combine_splitY3 (by decide) c_127 c_130
private def t_132 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,8⟩ 8) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨124,-8⟩ 6)) (.splitY3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨156,0⟩ 6) (.leaf ⟨1,1⟩ ⟨1,0⟩ ⟨148,-16⟩ 7))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_132 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-32768) (999424) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨-1,-7⟩ ⟨176,-24⟩ 6) (.leaf ⟨1,0⟩ ⟨-3,-7⟩ ⟨182,-46⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨154,0⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨152,0⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨136,-22⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨142,-18⟩ 6)))) (.splitX3 (.leafQ3 6) (.leafQ3 4)))
private theorem c_133 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-32768) (999424) (32768) (16384) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitY2 t_132 t_133
private theorem c_134 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-32768) (999424) (32768) (16384) t_134 = true := combine_splitY2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 8) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨-1,-4⟩ ⟨182,4⟩ 6) (.leafQ3 5)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨152,-24⟩ 7) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨160,-32⟩ 5))) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_135 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-32768) (1032192) (32768) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitY3 t_134 t_135
private theorem c_136 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-32768) (1015808) (32768) (32768) t_136 = true := combine_splitY3 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .splitX3 t_131 t_136
private theorem c_137 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-65536) (1015808) (65536) (32768) t_137 = true := combine_splitX3 (by decide) c_131 c_136
private def t_138 : TwoVarTree := .skip
private theorem c_138 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-65536) (1015808) (65536) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-65536) (1015808) (65536) (32768) t_139 = true := combine_splitX2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .splitY2 t_118 t_139
private theorem c_140 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-65536) (1015808) (65536) (32768) t_140 = true := combine_splitY2 (by decide) c_118 c_139
private def t_141 : TwoVarTree := .splitY3 t_105 t_140
private theorem c_141 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-65536) (983040) (65536) (65536) t_141 = true := combine_splitY3 (by decide) c_105 c_140
private def t_142 : TwoVarTree := .splitX3 t_74 t_141
private theorem c_142 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-131072) (983040) (131072) (65536) t_142 = true := combine_splitX3 (by decide) c_74 c_141
private def t_143 : TwoVarTree := .skip
private theorem c_143 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (-131072) (983040) (131072) (65536) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitX2 t_142 t_143
private theorem c_144 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-131072) (983040) (131072) (65536) t_144 = true := combine_splitX2 (by decide) c_142 c_143

def s3_tree_14 : TwoVarTree := t_144
theorem s3_cert_14 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-131072) (983040) (131072) (65536) s3_tree_14 = true := c_144

end DualSmale
