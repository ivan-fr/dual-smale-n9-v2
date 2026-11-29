import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨62,2⟩ ⟨-2,-1⟩ ⟨0,1⟩ 7) .skip))) .skip) .skip))) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-983040) (327680) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,-2⟩ ⟨1,-3⟩ 4)) .skip)) .skip))) .skip) .skip)
private theorem c_1 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-1015808) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨132,12⟩ ⟨4,-12⟩ 5)) .skip)) .skip)
private theorem c_2 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-966656) (278528) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨120,0⟩ ⟨2,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨120,8⟩ ⟨3,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨118,-8⟩ ⟨3,-6⟩ 4))) (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨1,-1⟩ 7))
private theorem c_3 : checkTwoVarTree true (-245760) (933888) (16384) (16384) (-933888) (278528) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨126,12⟩ ⟨3,-8⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨2,-8⟩ 4))) (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)))
private theorem c_4 : checkTwoVarTree true (-212992) (933888) (16384) (16384) (-933888) (278528) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-933888) (278528) (16384) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-950272) (278528) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨1,-11⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨114,0⟩ ⟨1,-3⟩ 5))) (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-4⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨128,-6⟩ ⟨2,-3⟩ 5))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨118,-8⟩ ⟨3,-5⟩ 5) (.leaf ⟨1,0⟩ ⟨134,14⟩ ⟨3,-8⟩ 4)))))
private theorem c_7 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-950272) (311296) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-950272) (294912) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨1,-3⟩ 6) (.leaf ⟨1,0⟩ ⟨128,-2⟩ ⟨1,-6⟩ 6)) (.leaf ⟨1,0⟩ ⟨178,-16⟩ ⟨0,-2⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨4,-7⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨124,-2⟩ ⟨4,-5⟩ 4))) (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨3,-7⟩ 4)))
private theorem c_9 : checkTwoVarTree true (-245760) (958464) (16384) (8192) (-950272) (294912) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨4,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨4,-5⟩ 4)) (.leaf ⟨1,0⟩ ⟨174,-48⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (-245760) (974848) (16384) (8192) (-950272) (294912) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-245760) (966656) (16384) (16384) (-950272) (294912) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨124,6⟩ ⟨4,-6⟩ 5) (.leaf ⟨1,0⟩ ⟨118,0⟩ ⟨2,-8⟩ 7)) (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨158,0⟩ ⟨1,-1⟩ 5)))
private theorem c_12 : checkTwoVarTree true (-212992) (958464) (16384) (8192) (-950272) (294912) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,0⟩ ⟨190,-60⟩ ⟨0,-4⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,-2⟩ ⟨3,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨184,-48⟩ ⟨0,-8⟩ 3)))
private theorem c_13 : checkTwoVarTree true (-212992) (974848) (16384) (8192) (-950272) (294912) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-212992) (966656) (16384) (16384) (-950272) (294912) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-950272) (294912) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitY2 t_8 t_15
private theorem c_16 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-950272) (294912) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨124,0⟩ ⟨0,-4⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-6⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨122,-20⟩ ⟨1,-1⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨128,-4⟩ ⟨0,-1⟩ 4)))))
private theorem c_17 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-966656) (278528) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨110,8⟩ ⟨3,-3⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨2,-4⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨130,8⟩ ⟨2,-7⟩ 4) (.leaf ⟨1,0⟩ ⟨120,-4⟩ ⟨1,-6⟩ 5))))
private theorem c_18 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-933888) (278528) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨180,-32⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨144,-8⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨126,4⟩ ⟨1,-3⟩ 6)))
private theorem c_19 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-933888) (278528) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-933888) (278528) (16384) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX3 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-950272) (278528) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨1,-2⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,-16⟩ ⟨1,-2⟩ 4)))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,-4⟩ ⟨2,-8⟩ 6) .skip))))
private theorem c_22 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-966656) (311296) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨2,-5⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,-2⟩ ⟨1,-5⟩ 4)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨128,12⟩ ⟨2,-8⟩ 4) .skip)) .skip))
private theorem c_23 : checkTwoVarTree true (-163840) (933888) (32768) (16384) (-933888) (311296) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨140,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨162,-32⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨124,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨128,-6⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨188,60⟩ ⟨5,-7⟩ 3))))
private theorem c_24 : checkTwoVarTree true (-163840) (966656) (32768) (16384) (-933888) (311296) (16384) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-933888) (311296) (16384) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-950272) (311296) (32768) (16384) t_26 = true := combine_splitX3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitY3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-950272) (294912) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitX2 t_16 t_27
private theorem c_28 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-950272) (294912) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_16 c_27
private def t_29 : TwoVarTree := .splitX3 t_1 t_28
private theorem c_29 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-983040) (294912) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_1 c_28
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-1015808) (360448) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,8⟩ ⟨5,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨160,20⟩ ⟨4,-6⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨138,4⟩ ⟨4,-6⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,18⟩ ⟨3,-6⟩ 3)) .skip))))
private theorem c_31 : checkTwoVarTree true (-229376) (933888) (32768) (16384) (-950272) (344064) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨174,-32⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (-245760) (966656) (16384) (16384) (-950272) (344064) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨3,-6⟩ 4) (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨2,-4⟩ 4))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨140,2⟩ ⟨4,-9⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨2,-5⟩ 4))) (.leaf ⟨1,0⟩ ⟨212,26⟩ ⟨5,-6⟩ 4)))
private theorem c_33 : checkTwoVarTree true (-212992) (966656) (16384) (16384) (-950272) (344064) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-229376) (966656) (32768) (16384) (-950272) (344064) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-950272) (344064) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨160,8⟩ ⟨8,-14⟩ 6) .skip)) .skip))
private theorem c_36 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-966656) (376832) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨142,16⟩ ⟨7,-12⟩ 4)) .skip)) .skip) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨158,0⟩ ⟨4,-7⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨178,-16⟩ ⟨3,-6⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,2⟩ ⟨5,-9⟩ 6) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨4,-8⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨2,-10⟩ 3) (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨2,-3⟩ 4)))))
private theorem c_37 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-933888) (376832) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-950272) (376832) (32768) (16384) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-950272) (360448) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,0⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨1,-1⟩ 6)) (.leaf ⟨1,0⟩ ⟨160,-22⟩ ⟨1,-3⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨3,-4⟩ 5) (.leaf ⟨1,0⟩ ⟨126,-2⟩ ⟨1,-7⟩ 5)) (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨1,-1⟩ 5)))))
private theorem c_40 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-950272) (344064) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨1,-3⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-18⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨2,-5⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-4⟩ ⟨3,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨128,-16⟩ ⟨2,-4⟩ 4))))))
private theorem c_41 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-950272) (376832) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-950272) (360448) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-950272) (360448) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitX3 t_30 t_43
private theorem c_44 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-983040) (360448) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_30 c_43
private def t_45 : TwoVarTree := .splitY3 t_29 t_44
private theorem c_45 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-983040) (327680) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_29 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,-1⟩ ⟨218,-24⟩ ⟨7,-21⟩ 3)) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_46 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-1015808) (294912) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨188,-64⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨184,-40⟩ ⟨0,-4⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨176,-16⟩ ⟨0,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-10⟩ ⟨3,-4⟩ 3))) (.leaf ⟨1,0⟩ ⟨194,-64⟩ ⟨0,-4⟩ 5)))
private theorem c_47 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-950272) (294912) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-983040) (294912) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_49 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-1015808) (360448) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨186,-48⟩ ⟨0,0⟩ 5))
private theorem c_50 : checkTwoVarTree true (-245760) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨2,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨2,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨114,2⟩ ⟨0,0⟩ 7)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨0,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨3,-10⟩ 4)) (.leaf ⟨1,0⟩ ⟨188,-40⟩ ⟨0,-4⟩ 4))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_51 : checkTwoVarTree true (-212992) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-950272) (360448) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-983040) (360448) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitY3 t_48 t_53
private theorem c_54 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-983040) (327680) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_48 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨1,-3⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨5,-9⟩ 7) .skip)) (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-34⟩ ⟨3,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-42⟩ ⟨1,-2⟩ 5))))
private theorem c_55 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-983040) (327680) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-983040) (327680) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨1,-2⟩ 5) .skip)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨150,-24⟩ ⟨1,-2⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨1,-2⟩ 5)))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨0,-1⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,-16⟩ ⟨1,-2⟩ 5)))))
private theorem c_57 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-1015808) (294912) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨158,-32⟩ ⟨1,-1⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,0⟩ ⟨138,-28⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨212,-46⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,0⟩ ⟨174,-48⟩ ⟨1,-2⟩ 5))
private theorem c_58 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨158,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨152,2⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨1,0⟩ ⟨154,-38⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨1,-1⟩ ⟨218,16⟩ ⟨5,-23⟩ 3) (.leaf ⟨1,1⟩ ⟨176,-14⟩ ⟨0,-2⟩ 3))))
private theorem c_59 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-950272) (294912) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_57 t_60
private theorem c_61 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-983040) (294912) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-1015808) (360448) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨172,20⟩ ⟨4,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨134,-24⟩ ⟨1,-3⟩ 5)) (.leaf ⟨1,0⟩ ⟨184,-56⟩ ⟨0,-8⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨142,-16⟩ ⟨3,-10⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨178,-34⟩ ⟨2,-5⟩ 4)))
private theorem c_63 : checkTwoVarTree true (-180224) (991232) (16384) (8192) (-950272) (360448) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨168,-32⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨190,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨176,-32⟩ ⟨2,-10⟩ 5) (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨0,0⟩ 4)))
private theorem c_64 : checkTwoVarTree true (-180224) (1007616) (16384) (8192) (-950272) (360448) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,-10⟩ ⟨3,-6⟩ 4) (.leaf ⟨1,0⟩ ⟨124,-16⟩ ⟨1,-2⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨158,20⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨126,0⟩ ⟨0,-3⟩ 4))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨3,-5⟩ 4)))
private theorem c_66 : checkTwoVarTree true (-147456) (991232) (16384) (8192) (-950272) (360448) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨170,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨162,-18⟩ ⟨2,-5⟩ 5) (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨1,-1⟩ 5)))
private theorem c_67 : checkTwoVarTree true (-147456) (1007616) (16384) (8192) (-950272) (360448) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-950272) (360448) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX3 t_62 t_69
private theorem c_70 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-983040) (360448) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_62 c_69
private def t_71 : TwoVarTree := .splitY3 t_61 t_70
private theorem c_71 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-983040) (327680) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_61 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨1,0⟩ ⟨170,-32⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,0⟩ ⟨216,-16⟩ ⟨0,-2⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_72 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-983040) (294912) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_73 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-1015808) (360448) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨0,0⟩ 8) (.splitX3 (.leaf ⟨1,0⟩ ⟨210,-44⟩ ⟨4,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨202,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,1⟩ ⟨196,-16⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨3,-4⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨154,8⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨176,-16⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,1⟩ ⟨176,-16⟩ ⟨0,-2⟩ 5)))
private theorem c_74 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-950272) (360448) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-983040) (360448) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY3 t_72 t_75
private theorem c_76 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-983040) (327680) (65536) (65536) t_76 = true := combine_splitY3 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitY2 t_71 t_76
private theorem c_77 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-983040) (327680) (65536) (65536) t_77 = true := combine_splitY2 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitX2 t_56 t_77
private theorem c_78 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-983040) (327680) (65536) (65536) t_78 = true := combine_splitX2 (by decide) c_56 c_77
private def t_79 : TwoVarTree := .splitY2 t_45 t_78
private theorem c_79 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-983040) (327680) (65536) (65536) t_79 = true := combine_splitY2 (by decide) c_45 c_78
private def t_80 : TwoVarTree := .skip
private theorem c_80 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-1015808) (294912) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨0,-1⟩ 3) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨164,32⟩ ⟨1,-12⟩ 3)))) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨148,32⟩ ⟨0,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨132,20⟩ ⟨0,-2⟩ 5))) .skip)))
private theorem c_81 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-1015808) (294912) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨192,-20⟩ ⟨0,-7⟩ 3)) (.leaf ⟨1,0⟩ ⟨168,-32⟩ ⟨0,-1⟩ 5)) (.leaf ⟨1,0⟩ ⟨218,-22⟩ ⟨1,-2⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨190,-22⟩ ⟨-1,-7⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,-1⟩ 7))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_82 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-1015808) (294912) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-1015808) (294912) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨148,40⟩ ⟨2,-4⟩ 4) .skip)) .skip)) .skip) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨0,-1⟩ 5)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨0,-1⟩ 5))) (.leaf ⟨1,0⟩ ⟨194,-10⟩ ⟨1,-2⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨182,-30⟩ ⟨-1,-7⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨150,16⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨1,-3⟩ 5)))) (.leaf ⟨1,0⟩ ⟨208,-30⟩ ⟨1,-4⟩ 4))))
private theorem c_84 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-1015808) (294912) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-1015808) (294912) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY2 t_80 t_85
private theorem c_86 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-1015808) (294912) (32768) (32768) t_86 = true := combine_splitY2 (by decide) c_80 c_85
private def t_87 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨124,-16⟩ ⟨0,-1⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨100,16⟩ ⟨0,-2⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨0,-1⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨134,20⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨0,-6⟩ 4)))) .skip)))
private theorem c_87 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-966656) (278528) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨126,-16⟩ ⟨0,-1⟩ 3) .skip)))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip))
private theorem c_88 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-933888) (278528) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨148,56⟩ ⟨1,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨140,12⟩ ⟨0,-4⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨120,16⟩ ⟨0,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨124,18⟩ ⟨0,-2⟩ 5)) (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨0,-1⟩ 7)))
private theorem c_89 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-933888) (278528) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-933888) (278528) (16384) (16384) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX3 t_87 t_90
private theorem c_91 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-950272) (278528) (32768) (16384) t_91 = true := combine_splitX3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨88,16⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨88,8⟩ ⟨0,-2⟩ 4))) (.leaf ⟨1,0⟩ ⟨178,20⟩ ⟨2,-7⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨134,36⟩ ⟨1,-4⟩ 3))) (.leaf ⟨1,0⟩ ⟨160,-24⟩ ⟨-1,-7⟩ 5)))))
private theorem c_92 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-950272) (311296) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-950272) (294912) (32768) (32768) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,22⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,0⟩ ⟨140,40⟩ ⟨2,-5⟩ 3)) (.leaf ⟨1,2⟩ ⟨188,48⟩ ⟨2,-5⟩ 6)) (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨136,20⟩ ⟨1,-4⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨152,16⟩ ⟨1,-3⟩ 2))) (.leaf ⟨1,1⟩ ⟨164,36⟩ ⟨1,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨138,16⟩ ⟨1,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨1,-1⟩ 5)))))
private theorem c_94 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-950272) (278528) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,1⟩ ⟨140,58⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨124,22⟩ ⟨1,-5⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨142,30⟩ ⟨0,-5⟩ 5))) (.leaf ⟨1,0⟩ ⟨160,48⟩ ⟨2,-7⟩ 4)) (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨118,0⟩ ⟨0,-2⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨0,-2⟩ 3))) .skip) (.leaf ⟨1,0⟩ ⟨160,-26⟩ ⟨-1,-7⟩ 5)))))
private theorem c_95 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-950272) (311296) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-950272) (294912) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX2 t_93 t_96
private theorem c_97 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-950272) (294912) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_93 c_96
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨156,-22⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨124,18⟩ ⟨0,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨188,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨140,-16⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨102,16⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨86,0⟩ ⟨0,-1⟩ 5))) (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨0,-1⟩ 4)))
private theorem c_98 : checkTwoVarTree true (-114688) (991232) (16384) (8192) (-950272) (294912) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨0,-1⟩ 7) (.splitX3 (.leaf ⟨1,-1⟩ ⟨218,-74⟩ ⟨2,-11⟩ 3) (.leaf ⟨1,1⟩ ⟨204,-16⟩ ⟨0,-1⟩ 3)))
private theorem c_99 : checkTwoVarTree true (-114688) (1007616) (16384) (8192) (-950272) (294912) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨152,24⟩ ⟨0,-6⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨140,24⟩ ⟨0,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨134,8⟩ ⟨0,-3⟩ 3))) (.leaf ⟨1,2⟩ ⟨194,18⟩ ⟨0,-3⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨116,16⟩ ⟨0,-6⟩ 7) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,12⟩ ⟨-1,-6⟩ 4))) (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨0,-1⟩ 4)))
private theorem c_101 : checkTwoVarTree true (-81920) (991232) (16384) (8192) (-950272) (294912) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨0,-1⟩ 7) (.splitX3 (.leaf ⟨1,0⟩ ⟨180,-18⟩ ⟨0,-7⟩ 4) (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨0,-1⟩ 3)))
private theorem c_102 : checkTwoVarTree true (-81920) (1007616) (16384) (8192) (-950272) (294912) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX2 t_100 t_103
private theorem c_104 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-950272) (294912) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_100 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨186,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨164,-42⟩ ⟨0,-2⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨198,10⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨214,-8⟩ ⟨0,-1⟩ 5)))
private theorem c_105 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-950272) (294912) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-950272) (294912) (32768) (32768) t_106 = true := combine_splitY2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨164,4⟩ ⟨1,-6⟩ 5) (.leaf ⟨1,2⟩ ⟨210,30⟩ ⟨0,-2⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨124,18⟩ ⟨0,-3⟩ 6) (.leaf ⟨1,1⟩ ⟨120,8⟩ ⟨1,-5⟩ 8)) (.leaf ⟨1,2⟩ ⟨184,24⟩ ⟨1,-4⟩ 5))) (.splitY3 (.leaf ⟨1,0⟩ ⟨198,26⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨178,28⟩ ⟨0,-2⟩ 5)))
private theorem c_107 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨138,12⟩ ⟨1,-1⟩ 3) (.splitY2 (.leaf ⟨2,3⟩ ⟨180,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,1⟩ ⟨170,-24⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨134,10⟩ ⟨1,-1⟩ 2)) (.splitY3 (.leaf ⟨1,0⟩ ⟨134,10⟩ ⟨1,-1⟩ 3) .skip)) (.leaf ⟨1,1⟩ ⟨152,-20⟩ ⟨0,-1⟩ 4)))
private theorem c_108 : checkTwoVarTree true (-16384) (991232) (16384) (8192) (-950272) (294912) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨198,-14⟩ ⟨0,-1⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨176,-22⟩ ⟨-2,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨184,-40⟩ ⟨0,-1⟩ 3)))
private theorem c_109 : checkTwoVarTree true (-16384) (1007616) (16384) (8192) (-950272) (294912) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-950272) (294912) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_107 t_110
private theorem c_111 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-950272) (294912) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨214,26⟩ ⟨1,-2⟩ 5)) (.leaf ⟨1,2⟩ ⟨186,-16⟩ ⟨0,-1⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨172,-32⟩ ⟨0,-1⟩ 7) (.leaf ⟨1,1⟩ ⟨204,-56⟩ ⟨0,-1⟩ 4)))
private theorem c_112 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-950272) (294912) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-950272) (294912) (32768) (32768) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX2 t_106 t_113
private theorem c_114 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-950272) (294912) (32768) (32768) t_114 = true := combine_splitX2 (by decide) c_106 c_113
private def t_115 : TwoVarTree := .splitY2 t_97 t_114
private theorem c_115 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-950272) (294912) (32768) (32768) t_115 = true := combine_splitY2 (by decide) c_97 c_114
private def t_116 : TwoVarTree := .splitX3 t_86 t_115
private theorem c_116 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-983040) (294912) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_86 c_115
private def t_117 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨184,-8⟩ ⟨2,-5⟩ 5) .skip) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨176,-20⟩ ⟨0,-9⟩ 6) .skip) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨204,-48⟩ ⟨-1,-4⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨198,-46⟩ ⟨0,-4⟩ 3))))))))
private theorem c_117 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-1015808) (360448) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨124,-4⟩ ⟨0,-7⟩ 6) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨110,24⟩ ⟨2,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨146,34⟩ ⟨1,-7⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨118,22⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨134,20⟩ ⟨1,-5⟩ 8))))))
private theorem c_118 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-950272) (344064) (32768) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨140,0⟩ ⟨3,-7⟩ 4) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨2,-4⟩ 3) .skip)))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,32⟩ ⟨3,-7⟩ 3)) (.leaf ⟨1,1⟩ ⟨128,24⟩ ⟨2,-7⟩ 8))) .skip))))
private theorem c_119 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-950272) (376832) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-950272) (360448) (32768) (32768) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨156,32⟩ ⟨3,-6⟩ 5)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨122,10⟩ ⟨1,-4⟩ 6) (.leaf ⟨1,1⟩ ⟨112,8⟩ ⟨1,-2⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,-8⟩ ⟨0,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 4))))))) .skip)
private theorem c_121 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-950272) (360448) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-950272) (360448) (32768) (32768) t_122 = true := combine_splitX2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨1,-2⟩ 4) (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨106,16⟩ ⟨0,-1⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨200,20⟩ ⟨3,-7⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨158,36⟩ ⟨3,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨152,32⟩ ⟨3,-7⟩ 4))))
private theorem c_123 : checkTwoVarTree true (-114688) (991232) (16384) (8192) (-950272) (360448) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨140,20⟩ ⟨1,-8⟩ 5) (.leaf ⟨1,1⟩ ⟨108,4⟩ ⟨0,-3⟩ 7)) (.leaf ⟨1,1⟩ ⟨178,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨2,-4⟩ 8) (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨0,-1⟩ 5)))
private theorem c_124 : checkTwoVarTree true (-114688) (1007616) (16384) (8192) (-950272) (360448) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨126,0⟩ ⟨0,-1⟩ 8)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨116,0⟩ ⟨2,-7⟩ 6) (.leaf ⟨1,1⟩ ⟨158,28⟩ ⟨2,-5⟩ 4)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨112,0⟩ ⟨1,-7⟩ 8) (.leaf ⟨1,1⟩ ⟨150,18⟩ ⟨1,-5⟩ 5)) (.leaf ⟨1,1⟩ ⟨160,-16⟩ ⟨0,-1⟩ 4)) (.splitX3 (.leaf ⟨1,-1⟩ ⟨218,-24⟩ ⟨1,-22⟩ 4) (.leaf ⟨1,1⟩ ⟨166,0⟩ ⟨0,-1⟩ 5))))
private theorem c_126 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-950272) (360448) (32768) (32768) t_127 = true := combine_splitX2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨206,-12⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨182,-18⟩ ⟨0,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨186,-20⟩ ⟨0,-4⟩ 6)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨160,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,2⟩ ⟨218,-8⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,-1⟩ ⟨218,-34⟩ ⟨3,-14⟩ 3)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_128 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-950272) (360448) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-950272) (360448) (32768) (32768) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨0,-1⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-4⟩ 6) (.leaf ⟨1,1⟩ ⟨142,16⟩ ⟨2,-4⟩ 4))))
private theorem c_130 : checkTwoVarTree true (-49152) (991232) (16384) (8192) (-950272) (360448) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨126,4⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨1,-3⟩ 5)) (.leaf ⟨1,2⟩ ⟨160,0⟩ ⟨0,-1⟩ 7)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨152,34⟩ ⟨3,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨134,16⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨198,12⟩ ⟨1,-4⟩ 3)))
private theorem c_131 : checkTwoVarTree true (-49152) (1007616) (16384) (8192) (-950272) (360448) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_132 = true := combine_splitY2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨176,0⟩ ⟨0,-5⟩ 4)) (.leaf ⟨1,0⟩ ⟨150,10⟩ ⟨2,-3⟩ 8)) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨160,32⟩ ⟨0,-6⟩ 6) (.leaf ⟨1,0⟩ ⟨122,-6⟩ ⟨0,-2⟩ 2))) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨132,12⟩ ⟨1,-2⟩ 4) .skip) (.splitX2 (.leaf ⟨1,2⟩ ⟨138,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨0,-1⟩ 4)))))
private theorem c_133 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-950272) (360448) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := .splitX2 t_132 t_133
private theorem c_134 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-950272) (360448) (32768) (32768) t_134 = true := combine_splitX2 (by decide) c_132 c_133
private def t_135 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨154,-22⟩ ⟨1,-2⟩ 6) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,-1⟩ ⟨218,-34⟩ ⟨2,-10⟩ 3) (.leaf ⟨1,2⟩ ⟨218,-24⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,-1⟩ ⟨218,-46⟩ ⟨1,-12⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨2,-2⟩ 3)))
private theorem c_135 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-950272) (360448) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitY2 t_134 t_135
private theorem c_136 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-950272) (360448) (32768) (32768) t_136 = true := combine_splitY2 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .splitX2 t_129 t_136
private theorem c_137 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-950272) (360448) (32768) (32768) t_137 = true := combine_splitX2 (by decide) c_129 c_136
private def t_138 : TwoVarTree := .splitY2 t_122 t_137
private theorem c_138 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-950272) (360448) (32768) (32768) t_138 = true := combine_splitY2 (by decide) c_122 c_137
private def t_139 : TwoVarTree := .splitX3 t_117 t_138
private theorem c_139 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-983040) (360448) (65536) (32768) t_139 = true := combine_splitX3 (by decide) c_117 c_138
private def t_140 : TwoVarTree := .splitY3 t_116 t_139
private theorem c_140 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-983040) (327680) (65536) (65536) t_140 = true := combine_splitY3 (by decide) c_116 c_139
private def t_141 : TwoVarTree := .splitX2 t_79 t_140
private theorem c_141 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-983040) (327680) (65536) (65536) t_141 = true := combine_splitX2 (by decide) c_79 c_140
private def t_142 : TwoVarTree := .splitY2 t_0 t_141
private theorem c_142 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-983040) (327680) (65536) (65536) t_142 = true := combine_splitY2 (by decide) c_0 c_141

def s3_tree_76 : TwoVarTree := t_142
theorem s3_cert_76 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-983040) (327680) (65536) (65536) s3_tree_76 = true := c_142

end DualSmale
