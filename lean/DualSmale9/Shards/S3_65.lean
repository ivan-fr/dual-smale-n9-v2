import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,4⟩ ⟨1,-12⟩ 5) (.leaf ⟨1,0⟩ ⟨130,4⟩ ⟨0,-7⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨1,-7⟩ 4))) (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨0,-1⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨124,26⟩ ⟨2,-5⟩ 6) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨136,4⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,-1⟩ 4))))))
private theorem c_0 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-1015808) (147456) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,8⟩ ⟨1,-7⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,20⟩ ⟨1,-12⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-2⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨134,8⟩ ⟨0,-2⟩ 4))))))
private theorem c_1 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-1015808) (180224) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-1015808) (163840) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,2⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨120,-8⟩ ⟨0,-3⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨1,-2⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨1,0⟩ ⟨128,4⟩ ⟨0,-6⟩ 5))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨0,-1⟩ 4))) .skip)))))
private theorem c_3 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-1015808) (163840) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-1015808) (163840) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨98,68⟩ ⟨0,-4⟩ ⟨-1,1⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,32⟩ ⟨3,-7⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨98,0⟩ ⟨0,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨98,68⟩ ⟨0,-4⟩ ⟨-1,1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨132,10⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨136,18⟩ ⟨2,-7⟩ 4)) (.leaf ⟨1,0⟩ ⟨158,-32⟩ ⟨0,-4⟩ 3))))
private theorem c_5 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-950272) (163840) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨102,68⟩ ⟨0,-4⟩ ⟨-1,1⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,-1⟩ 5))) (.splitY3 (.leaf ⟨98,64⟩ ⟨0,-4⟩ ⟨-1,1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨118,8⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨132,16⟩ ⟨1,-6⟩ 5)) (.leaf ⟨1,0⟩ ⟨162,-18⟩ ⟨0,-1⟩ 3))))
private theorem c_6 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-950272) (163840) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨140,-16⟩ ⟨0,-1⟩ 5)) (.leaf ⟨1,0⟩ ⟨180,-44⟩ ⟨0,-4⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨0,-1⟩ 8) (.splitX3 (.leaf ⟨1,0⟩ ⟨154,4⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨182,-52⟩ ⟨0,-2⟩ 3))) (.leaf ⟨1,0⟩ ⟨168,-32⟩ ⟨0,-1⟩ 5)))
private theorem c_8 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-950272) (163840) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-950272) (163840) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨102,64⟩ ⟨0,-4⟩ ⟨-1,1⟩ 4) (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,8⟩ ⟨1,-6⟩ 5) (.leaf ⟨1,0⟩ ⟨114,-4⟩ ⟨-1,-5⟩ 5))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,-6⟩ 3)) (.leaf ⟨1,0⟩ ⟨114,-2⟩ ⟨0,-6⟩ 6)))) (.splitY3 (.splitX3 .skip (.leaf ⟨106,60⟩ ⟨0,-4⟩ ⟨-1,1⟩ 2)) .skip)) (.leaf ⟨94,46⟩ ⟨-2,-3⟩ ⟨-1,1⟩ 2)))
private theorem c_10 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-950272) (163840) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨144,-4⟩ ⟨0,-1⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨136,4⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨174,40⟩ ⟨0,-4⟩ 3))) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨0,-1⟩ 5))
private theorem c_11 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-950272) (163840) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨116,-42⟩ ⟨0,0⟩ ⟨1,1⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨1,1⟩ ⟨140,8⟩ ⟨0,-6⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨130,8⟩ ⟨0,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨140,28⟩ ⟨0,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨180,-8⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨196,24⟩ ⟨1,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨162,0⟩ ⟨0,-1⟩ 3))))
private theorem c_12 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-950272) (163840) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-950272) (163840) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-950272) (163840) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitX2 t_9 t_14
private theorem c_15 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-950272) (163840) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .splitX3 t_4 t_15
private theorem c_16 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-983040) (163840) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_4 c_15
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,0⟩ ⟨132,8⟩ ⟨1,-5⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨122,0⟩ ⟨1,-6⟩ 5) (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨1,-6⟩ 6)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨130,4⟩ ⟨2,-8⟩ 5) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨1,-1⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,4⟩ ⟨1,-5⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,18⟩ ⟨1,-7⟩ 3)) .skip))))))
private theorem c_17 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-1015808) (229376) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-4⟩ 7) .skip)) .skip) .skip))) .skip)
private theorem c_18 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-1015808) (229376) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-1015808) (229376) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,-1⟩ 7)) (.splitX3 .skip (.leaf ⟨62,7⟩ ⟨-1,-2⟩ ⟨0,1⟩ 2)))
private theorem c_20 : checkTwoVarTree true (-245760) (925696) (16384) (8192) (-950272) (229376) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨134,10⟩ ⟨3,-8⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨124,18⟩ ⟨2,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨132,8⟩ ⟨2,-8⟩ 3))) (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨2,-8⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨1,-5⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨122,2⟩ ⟨2,-9⟩ 4))) (.leaf ⟨1,0⟩ ⟨168,16⟩ ⟨1,-1⟩ 4)))
private theorem c_21 : checkTwoVarTree true (-245760) (942080) (16384) (8192) (-950272) (229376) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨124,14⟩ ⟨1,-8⟩ 6) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨122,8⟩ ⟨1,-6⟩ 3))) (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨0,-1⟩ 4))) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨118,4⟩ ⟨1,-7⟩ 3)) .skip)) .skip) (.leaf ⟨62,7⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)))
private theorem c_23 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-950272) (229376) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨174,-48⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨124,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨176,-32⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_25 : checkTwoVarTree true (-245760) (966656) (16384) (16384) (-950272) (229376) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,4⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨174,-46⟩ ⟨0,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨128,2⟩ ⟨0,-4⟩ 4)) (.leaf ⟨1,0⟩ ⟨174,-32⟩ ⟨1,-1⟩ 3)))
private theorem c_26 : checkTwoVarTree true (-212992) (958464) (16384) (8192) (-950272) (229376) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨164,-32⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨202,-68⟩ ⟨0,-4⟩ 3)))
private theorem c_27 : checkTwoVarTree true (-212992) (974848) (16384) (8192) (-950272) (229376) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-212992) (966656) (16384) (16384) (-950272) (229376) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-950272) (229376) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY2 t_24 t_29
private theorem c_30 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-950272) (229376) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_24 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-4⟩ 5))) .skip) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_31 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-950272) (212992) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨64,2⟩ ⟨-2,-1⟩ ⟨0,1⟩ 2) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,18⟩ ⟨1,-7⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨144,6⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨128,-8⟩ ⟨0,-1⟩ 3))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨120,4⟩ ⟨1,-7⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨128,2⟩ ⟨0,-1⟩ 4)))))
private theorem c_32 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-950272) (245760) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-950272) (229376) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,-8⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨128,2⟩ ⟨0,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨162,-32⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-2⟩ 6) (.leaf ⟨1,0⟩ ⟨130,12⟩ ⟨3,-6⟩ 5)) (.leaf ⟨1,0⟩ ⟨158,-20⟩ ⟨0,-1⟩ 4)))
private theorem c_34 : checkTwoVarTree true (-180224) (958464) (16384) (8192) (-950272) (229376) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨152,2⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨164,16⟩ ⟨0,-2⟩ 4)))
private theorem c_35 : checkTwoVarTree true (-180224) (974848) (16384) (8192) (-950272) (229376) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-180224) (966656) (16384) (16384) (-950272) (229376) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,4⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨136,16⟩ ⟨2,-5⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨116,-8⟩ ⟨1,-6⟩ 7) (.leaf ⟨1,0⟩ ⟨118,4⟩ ⟨2,-5⟩ 5)) (.splitX2 (.leaf ⟨1,1⟩ ⟨130,26⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,0⟩ ⟨184,56⟩ ⟨3,-7⟩ 3))))
private theorem c_37 : checkTwoVarTree true (-147456) (958464) (16384) (8192) (-950272) (229376) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨142,-2⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨0,-2⟩ 4)))
private theorem c_38 : checkTwoVarTree true (-147456) (974848) (16384) (8192) (-950272) (229376) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-147456) (966656) (16384) (16384) (-950272) (229376) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-950272) (229376) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY2 t_33 t_40
private theorem c_41 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-950272) (229376) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_33 c_40
private def t_42 : TwoVarTree := .splitX2 t_30 t_41
private theorem c_42 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-950272) (229376) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_30 c_41
private def t_43 : TwoVarTree := .splitX3 t_19 t_42
private theorem c_43 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-983040) (229376) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_19 c_42
private def t_44 : TwoVarTree := .splitY3 t_16 t_43
private theorem c_44 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-983040) (196608) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_16 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨198,20⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨144,18⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,0⟩ ⟨156,-16⟩ ⟨0,-4⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_45 : checkTwoVarTree true (-245760) (999424) (16384) (16384) (-1015808) (163840) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨164,-8⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨0,-1⟩ 5))) (.splitY3 (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8)))
private theorem c_46 : checkTwoVarTree true (-212992) (999424) (16384) (16384) (-1015808) (163840) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-1015808) (163840) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨106,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨200,-72⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨188,-8⟩ ⟨0,0⟩ 3)))
private theorem c_48 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-950272) (163840) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-983040) (163840) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨156,0⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨0,-1⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨1,-2⟩ 4)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_50 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-1015808) (229376) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨3,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨1,-2⟩ 7))
private theorem c_51 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-950272) (229376) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-983040) (229376) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-983040) (196608) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨180,-48⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨186,-40⟩ ⟨0,0⟩ 5))))
private theorem c_54 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-983040) (196608) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-983040) (196608) (65536) (65536) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨0,-1⟩ 8)))
private theorem c_56 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-1015808) (163840) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨0,-1⟩ 5))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨148,-8⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨118,4⟩ ⟨0,-2⟩ 6)) (.splitX3 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨122,16⟩ ⟨0,-1⟩ 5))))
private theorem c_57 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-1015808) (163840) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-1015808) (163840) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨158,-16⟩ ⟨0,-2⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,24⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨152,-16⟩ ⟨0,-1⟩ 4)))
private theorem c_59 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-950272) (163840) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-983040) (163840) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-2⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨126,-16⟩ ⟨0,-1⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨144,6⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨128,-8⟩ ⟨0,-1⟩ 4)))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨134,-24⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨0,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨156,-14⟩ ⟨0,-1⟩ 4))))
private theorem c_61 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-1015808) (229376) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨134,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨132,-4⟩ ⟨0,-1⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,-3⟩ 4)))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨194,12⟩ ⟨2,-7⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨0,-1⟩ 5))))
private theorem c_62 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-1015808) (229376) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-1015808) (229376) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨174,-32⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨160,0⟩ ⟨0,-1⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨214,22⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨152,42⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨136,-16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨0,-1⟩ 5)))
private theorem c_64 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-950272) (229376) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-983040) (229376) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY3 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-983040) (196608) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨174,-32⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨1,0⟩ ⟨200,-28⟩ ⟨-1,-6⟩ 7) (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨0,-1⟩ 5))) (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_67 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-983040) (163840) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨178,-48⟩ ⟨-2,-8⟩ 7) (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨1,0⟩ ⟨198,-4⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨0,-1⟩ 5))) (.splitX2 (.leaf ⟨1,1⟩ ⟨186,-32⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨204,-88⟩ ⟨0,-2⟩ 3)))
private theorem c_68 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-983040) (229376) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-983040) (196608) (65536) (65536) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-983040) (196608) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX2 t_55 t_70
private theorem c_71 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-983040) (196608) (65536) (65536) t_71 = true := combine_splitX2 (by decide) c_55 c_70
private def t_72 : TwoVarTree := .splitY2 t_44 t_71
private theorem c_72 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-983040) (196608) (65536) (65536) t_72 = true := combine_splitY2 (by decide) c_44 c_71

def s3_tree_65 : TwoVarTree := t_72
theorem s3_cert_65 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-983040) (196608) (65536) (65536) s3_tree_65 = true := c_72

end DualSmale
