import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨124,-16⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨142,4⟩ ⟨2,-5⟩ 5)) (.leaf ⟨1,0⟩ ⟨154,-10⟩ ⟨3,-5⟩ 4)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨144,14⟩ ⟨3,-4⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,32⟩ ⟨2,-8⟩ 4))) (.splitX2 (.leaf ⟨1,1⟩ ⟨146,16⟩ ⟨2,-9⟩ 5) (.leaf ⟨1,1⟩ ⟨112,0⟩ ⟨1,-5⟩ 5)))))
private theorem c_0 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-901120) (409600) (16384) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,12⟩ ⟨3,-6⟩ 5) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨90,8⟩ ⟨1,-2⟩ 5)) .skip)) (.splitX2 (.leaf ⟨1,1⟩ ⟨130,32⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨126,34⟩ ⟨2,-1⟩ 4))) (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨80,4⟩ ⟨1,-2⟩ 5)) .skip) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨124,24⟩ ⟨2,-5⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨120,16⟩ ⟨1,-8⟩ 4) (.leaf ⟨1,1⟩ ⟨150,20⟩ ⟨1,-7⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-868352) (409600) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨218,6⟩ ⟨3,-5⟩ 7) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨1,1⟩ ⟨168,-16⟩ ⟨1,-1⟩ 4)))
private theorem c_2 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-868352) (409600) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-868352) (409600) (16384) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-884736) (409600) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨152,-10⟩ ⟨3,-9⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨110,4⟩ ⟨2,-5⟩ 5)))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨156,56⟩ ⟨5,-11⟩ 7) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,16⟩ ⟨1,-9⟩ 4))))))
private theorem c_5 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-901120) (442368) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨150,8⟩ ⟨4,-6⟩ 4))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨134,38⟩ ⟨4,-5⟩ 3)) (.leaf ⟨1,1⟩ ⟨118,32⟩ ⟨1,-1⟩ 5))) .skip))
private theorem c_6 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-868352) (442368) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨180,54⟩ ⟨6,-5⟩ 6) (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨1,-1⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨144,16⟩ ⟨1,-10⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨116,0⟩ ⟨1,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨154,-10⟩ ⟨2,-5⟩ 3))) (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 5)))
private theorem c_7 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-868352) (442368) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-868352) (442368) (16384) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-884736) (442368) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitY3 t_4 t_9
private theorem c_10 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-884736) (425984) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨112,4⟩ ⟨1,-5⟩ 4)) .skip) .skip) (.splitX2 (.leaf ⟨1,1⟩ ⟨118,0⟩ ⟨0,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨0,-4⟩ 5))) (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨142,10⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,0⟩ ⟨158,10⟩ ⟨2,-3⟩ 2)) (.leaf ⟨1,2⟩ ⟨182,48⟩ ⟨3,-6⟩ 4)))))
private theorem c_11 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-901120) (409600) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨132,20⟩ ⟨1,-5⟩ 6) (.splitY2 (.leaf ⟨1,1⟩ ⟨136,62⟩ ⟨3,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨138,22⟩ ⟨2,-3⟩ 3)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨180,68⟩ ⟨3,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨154,24⟩ ⟨1,-3⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨194,64⟩ ⟨1,-3⟩ 4)))))
private theorem c_12 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-868352) (409600) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,2⟩ ⟨168,0⟩ ⟨0,-1⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨148,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨114,0⟩ ⟨0,-1⟩ 5)) (.leaf ⟨1,2⟩ ⟨176,0⟩ ⟨0,-1⟩ 4)))
private theorem c_13 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-868352) (409600) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-868352) (409600) (16384) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-884736) (409600) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨140,20⟩ ⟨3,-5⟩ 5) (.leaf ⟨1,1⟩ ⟨118,4⟩ ⟨2,-3⟩ 7))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨162,22⟩ ⟨3,-6⟩ 3))) .skip)))
private theorem c_16 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-901120) (442368) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨152,-12⟩ ⟨1,-6⟩ 3) .skip))) .skip) .skip)
private theorem c_17 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-868352) (442368) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨106,6⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨122,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨148,-24⟩ ⟨1,-6⟩ 3)) (.leaf ⟨1,0⟩ ⟨198,-12⟩ ⟨3,-4⟩ 4))
private theorem c_18 : checkTwoVarTree true (-49152) (966656) (16384) (16384) (-868352) (442368) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨144,32⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,0⟩ ⟨154,14⟩ ⟨3,-4⟩ 2)) (.splitY2 (.leaf ⟨1,0⟩ ⟨136,14⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,0⟩ ⟨158,14⟩ ⟨1,-6⟩ 3))) (.splitX2 (.leaf ⟨1,2⟩ ⟨138,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨136,0⟩ ⟨0,-1⟩ 4)))
private theorem c_19 : checkTwoVarTree true (-16384) (966656) (16384) (16384) (-868352) (442368) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-868352) (442368) (16384) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-868352) (442368) (16384) (16384) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitX3 t_16 t_21
private theorem c_22 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-884736) (442368) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitY3 t_15 t_22
private theorem c_23 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-884736) (425984) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_15 c_22
private def t_24 : TwoVarTree := .splitX2 t_10 t_23
private theorem c_24 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-884736) (425984) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_10 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨65,2⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,24⟩ ⟨3,-3⟩ 6) (.leaf ⟨1,0⟩ ⟨164,38⟩ ⟨4,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨168,0⟩ ⟨1,-2⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨0,-2⟩ 6) (.leaf ⟨1,0⟩ ⟨218,28⟩ ⟨4,-5⟩ 6)))
private theorem c_25 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨124,32⟩ ⟨3,-2⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨120,16⟩ ⟨1,-10⟩ 5) (.leaf ⟨1,0⟩ ⟨148,2⟩ ⟨2,-3⟩ 3))) (.leaf ⟨1,1⟩ ⟨142,-16⟩ ⟨0,-2⟩ 5)))
private theorem c_26 : checkTwoVarTree true (-81920) (925696) (16384) (8192) (-819200) (425984) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨2,-3⟩ 4)) (.leaf ⟨1,2⟩ ⟨152,0⟩ ⟨1,-1⟩ 3)))
private theorem c_27 : checkTwoVarTree true (-81920) (942080) (16384) (8192) (-819200) (425984) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨204,-16⟩ ⟨0,-2⟩ 6) (.leaf ⟨1,0⟩ ⟨214,-90⟩ ⟨0,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨160,0⟩ ⟨1,-1⟩ 7))
private theorem c_30 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-819200) (425984) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-819200) (425984) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.leaf ⟨78,28⟩ ⟨-1,-5⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,30⟩ ⟨2,-4⟩ 4) (.leaf ⟨1,0⟩ ⟨148,6⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,1⟩ ⟨148,56⟩ ⟨3,-7⟩ 4)) (.leaf ⟨1,2⟩ ⟨178,16⟩ ⟨1,-3⟩ 8)))
private theorem c_32 : checkTwoVarTree true (-49152) (925696) (16384) (8192) (-819200) (425984) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨218,62⟩ ⟨2,-2⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨170,32⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨186,44⟩ ⟨3,-4⟩ 4)) (.leaf ⟨1,1⟩ ⟨130,-6⟩ ⟨1,-1⟩ 3)))
private theorem c_33 : checkTwoVarTree true (-49152) (942080) (16384) (8192) (-819200) (425984) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨166,74⟩ ⟨3,-6⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨108,26⟩ ⟨0,-13⟩ ⟨0,2⟩ 3) .skip) (.splitY3 (.leaf ⟨1,1⟩ ⟨178,70⟩ ⟨3,-5⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨200,86⟩ ⟨4,-7⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_35 : checkTwoVarTree true (-16384) (925696) (16384) (8192) (-819200) (425984) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨154,26⟩ ⟨1,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,10⟩ ⟨2,-3⟩ 3) (.leaf ⟨1,2⟩ ⟨110,0⟩ ⟨0,-1⟩ 7)) (.leaf ⟨1,2⟩ ⟨164,-20⟩ ⟨0,-1⟩ 4)))
private theorem c_36 : checkTwoVarTree true (-16384) (942080) (16384) (8192) (-819200) (425984) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-819200) (425984) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_34 t_37
private theorem c_38 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-819200) (425984) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨202,8⟩ ⟨2,-3⟩ 5) (.splitY3 (.leaf ⟨1,2⟩ ⟨212,-52⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨200,-8⟩ ⟨1,-1⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨194,-28⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨218,76⟩ ⟨3,-2⟩ 3)) (.leaf ⟨1,2⟩ ⟨204,-40⟩ ⟨0,-1⟩ 5)))
private theorem c_39 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-819200) (425984) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-819200) (425984) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_31 t_40
private theorem c_41 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-819200) (425984) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_31 c_40
private def t_42 : TwoVarTree := .splitX3 t_24 t_41
private theorem c_42 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-851968) (425984) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_24 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨1,-1⟩ 7) (.splitX3 (.leaf ⟨1,0⟩ ⟨200,42⟩ ⟨7,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨208,-16⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,14⟩ ⟨3,-4⟩ 3))
private theorem c_43 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-884736) (425984) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨166,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨218,-14⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨154,-18⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨152,-28⟩ ⟨1,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨154,-38⟩ ⟨1,-2⟩ 3))
private theorem c_44 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-884736) (425984) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-884736) (425984) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.leaf ⟨1,2⟩ ⟨168,-50⟩ ⟨0,0⟩ 7) (.leaf ⟨1,1⟩ ⟨200,-90⟩ ⟨0,0⟩ 3))
private theorem c_46 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-819200) (425984) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_48 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-851968) (425984) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-851968) (425984) (65536) (32768) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨204,22⟩ ⟨3,-4⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨176,-16⟩ ⟨0,-7⟩ 5) (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨4,-4⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨3,-4⟩ 5))
private theorem c_50 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-884736) (425984) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,2⟩ ⟨218,-30⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨154,-2⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨198,-6⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨1,1⟩ ⟨190,-14⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨166,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨1,1⟩ ⟨218,-30⟩ ⟨1,-1⟩ 2))))
private theorem c_51 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-884736) (425984) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-884736) (425984) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨160,-88⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨0,-1⟩ 7))
private theorem c_53 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-819200) (425984) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-851968) (425984) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-2⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨174,-90⟩ ⟨0,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨210,-34⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_55 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-851968) (425984) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-851968) (425984) (65536) (32768) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_49 t_56
private theorem c_57 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-851968) (425984) (65536) (32768) t_57 = true := combine_splitX2 (by decide) c_49 c_56
private def t_58 : TwoVarTree := .splitY2 t_42 t_57
private theorem c_58 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-851968) (425984) (65536) (32768) t_58 = true := combine_splitY2 (by decide) c_42 c_57
private def t_59 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-2⟩ ⟨5,-7⟩ 4) (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨136,24⟩ ⟨2,-3⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨204,22⟩ ⟨5,-5⟩ 5)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨160,66⟩ ⟨6,-9⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,16⟩ ⟨2,-11⟩ 4))) (.leaf ⟨1,0⟩ ⟨154,-16⟩ ⟨3,-7⟩ 4)))))
private theorem c_59 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-884736) (475136) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨172,0⟩ ⟨5,-10⟩ 4) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨130,8⟩ ⟨4,-6⟩ 4)))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨148,44⟩ ⟨6,-6⟩ 6) (.leaf ⟨1,1⟩ ⟨160,60⟩ ⟨6,-6⟩ 6))))))
private theorem c_60 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-884736) (507904) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-884736) (491520) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,16⟩ ⟨2,-8⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨144,32⟩ ⟨3,-7⟩ 5) .skip)) (.leaf ⟨1,0⟩ ⟨154,-18⟩ ⟨1,-3⟩ 5)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨164,18⟩ ⟨2,-8⟩ 5))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,8⟩ ⟨3,-6⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨2,-2⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨202,70⟩ ⟨5,-6⟩ 3) .skip))) .skip)))))
private theorem c_62 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-884736) (491520) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-884736) (491520) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨164,-16⟩ ⟨4,-9⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨122,16⟩ ⟨4,-4⟩ 5) (.leaf ⟨1,1⟩ ⟨124,4⟩ ⟨4,-5⟩ 4))) (.leaf ⟨1,1⟩ ⟨140,-16⟩ ⟨1,-2⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,22⟩ ⟨6,-7⟩ 4)))
private theorem c_64 : checkTwoVarTree true (-114688) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨154,-10⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,2⟩ ⟨176,-4⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨5,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨1,1⟩ ⟨192,-12⟩ ⟨4,-8⟩ 4)))
private theorem c_65 : checkTwoVarTree true (-114688) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,16⟩ ⟨3,-10⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,24⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨168,0⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨196,36⟩ ⟨7,-8⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨196,0⟩ ⟨5,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨176,-32⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨154,-34⟩ ⟨3,-7⟩ 7)))
private theorem c_67 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-884736) (491520) (32768) (32768) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-26⟩ ⟨4,-7⟩ 7) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨194,-14⟩ ⟨1,-1⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-12⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨200,-60⟩ ⟨0,-2⟩ 4))) (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨3,-6⟩ 3)))
private theorem c_69 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-884736) (491520) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-884736) (491520) (32768) (32768) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨158,24⟩ ⟨4,-6⟩ 3)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-2⟩ 4))) (.leaf ⟨1,0⟩ ⟨196,-68⟩ ⟨0,-8⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨176,-18⟩ ⟨3,-6⟩ 5)))
private theorem c_71 : checkTwoVarTree true (-49152) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨184,-28⟩ ⟨1,-7⟩ 4) (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨2,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,1⟩ ⟨182,-16⟩ ⟨1,-2⟩ 4)))
private theorem c_72 : checkTwoVarTree true (-49152) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨156,42⟩ ⟨3,-7⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨154,10⟩ ⟨2,-8⟩ 3))) (.splitX2 (.leaf ⟨1,2⟩ ⟨156,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨184,12⟩ ⟨1,-1⟩ 5))) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨154,14⟩ ⟨3,-3⟩ 6)))
private theorem c_74 : checkTwoVarTree true (-16384) (991232) (16384) (8192) (-884736) (491520) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨172,40⟩ ⟨5,-6⟩ 4) (.leaf ⟨1,1⟩ ⟨214,-14⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨184,10⟩ ⟨3,-9⟩ 2)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨152,2⟩ ⟨3,-5⟩ 5))) (.leaf ⟨1,1⟩ ⟨134,-6⟩ ⟨1,-2⟩ 3)))
private theorem c_75 : checkTwoVarTree true (-16384) (1007616) (16384) (8192) (-884736) (491520) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-884736) (491520) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-884736) (491520) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨174,-16⟩ ⟨1,-1⟩ 4) (.splitX3 (.leaf ⟨1,1⟩ ⟨172,-16⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,1⟩ ⟨208,-48⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨202,-48⟩ ⟨1,-2⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨218,22⟩ ⟨1,-2⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨198,44⟩ ⟨6,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨214,-22⟩ ⟨1,-3⟩ 3))) (.leaf ⟨1,1⟩ ⟨212,-16⟩ ⟨1,-1⟩ 3)))
private theorem c_78 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-884736) (491520) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-884736) (491520) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX2 t_70 t_79
private theorem c_80 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-884736) (491520) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_70 c_79
private def t_81 : TwoVarTree := .splitY2 t_63 t_80
private theorem c_81 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-884736) (491520) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_63 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨134,0⟩ ⟨2,-4⟩ 6) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨140,72⟩ ⟨7,-5⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨152,-30⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,0⟩ ⟨180,22⟩ ⟨5,-5⟩ 4)) (.leaf ⟨1,1⟩ ⟨158,-16⟩ ⟨1,-2⟩ 4)))
private theorem c_82 : checkTwoVarTree true (-114688) (933888) (16384) (16384) (-819200) (475136) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,76⟩ ⟨6,-5⟩ 3)) .skip) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨160,76⟩ ⟨6,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨156,32⟩ ⟨4,-6⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨112,0⟩ ⟨0,-11⟩ 6) (.leaf ⟨1,1⟩ ⟨144,16⟩ ⟨3,-6⟩ 3))) (.leaf ⟨1,1⟩ ⟨186,-16⟩ ⟨1,-2⟩ 4)))
private theorem c_83 : checkTwoVarTree true (-81920) (933888) (16384) (16384) (-819200) (475136) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-819200) (475136) (32768) (16384) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨162,0⟩ ⟨5,-8⟩ 3) (.leaf ⟨1,1⟩ ⟨160,66⟩ ⟨7,-10⟩ 4))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨162,76⟩ ⟨7,-10⟩ 4) .skip)) .skip))
private theorem c_85 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-835584) (507904) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨180,34⟩ ⟨6,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨152,-20⟩ ⟨2,-5⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨1,-2⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨140,32⟩ ⟨4,-7⟩ 5) (.leaf ⟨1,1⟩ ⟨174,76⟩ ⟨6,-8⟩ 7)) (.splitX2 (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨1,-2⟩ 4))))
private theorem c_86 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-802816) (507904) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-819200) (507904) (32768) (16384) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY3 t_84 t_87
private theorem c_88 : checkTwoVarTree true (-98304) (933888) (32768) (16384) (-819200) (491520) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨2,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨148,-16⟩ ⟨2,-2⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨154,-42⟩ ⟨2,-5⟩ 6) (.leaf ⟨1,1⟩ ⟨200,-16⟩ ⟨2,-3⟩ 3))) (.splitY3 (.leaf ⟨1,1⟩ ⟨192,-32⟩ ⟨0,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨210,58⟩ ⟨5,-3⟩ 4)))
private theorem c_89 : checkTwoVarTree true (-114688) (966656) (16384) (16384) (-819200) (491520) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨2,-3⟩ 6) (.leaf ⟨1,2⟩ ⟨218,-12⟩ ⟨1,-2⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨148,20⟩ ⟨4,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨144,16⟩ ⟨3,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨180,-24⟩ ⟨1,-2⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨192,-40⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,0⟩ ⟨212,24⟩ ⟨4,-5⟩ 4)))
private theorem c_90 : checkTwoVarTree true (-81920) (966656) (16384) (16384) (-819200) (491520) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-98304) (966656) (32768) (16384) (-819200) (491520) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_88 t_91
private theorem c_92 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-819200) (491520) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨112,6⟩ ⟨1,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨160,0⟩ ⟨3,-6⟩ 3)) (.leaf ⟨1,1⟩ ⟨128,8⟩ ⟨2,-5⟩ 7))) (.splitY3 (.splitY2 .skip (.leaf ⟨3,4⟩ ⟨134,-6⟩ ⟨0,-2⟩ 6)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨154,20⟩ ⟨3,-3⟩ 4)))))
private theorem c_93 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-835584) (475136) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,-13⟩ ⟨0,0⟩ 5) (.leaf ⟨1,1⟩ ⟨218,84⟩ ⟨5,-3⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨148,16⟩ ⟨1,-5⟩ 7) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,-13⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨100,-2⟩ ⟨0,-1⟩ 4))) (.leaf ⟨1,1⟩ ⟨218,40⟩ ⟨1,-2⟩ 4)))
private theorem c_94 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-802816) (475136) (16384) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-819200) (475136) (32768) (16384) t_95 = true := combine_splitX3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨0,-2⟩ 7) (.leaf ⟨1,3⟩ ⟨218,-4⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,1⟩ ⟨134,-6⟩ ⟨1,-2⟩ 3)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨166,16⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨204,38⟩ ⟨2,-4⟩ 3)) (.leaf ⟨2,5⟩ ⟨218,-28⟩ ⟨0,-1⟩ 6)) (.leaf ⟨1,1⟩ ⟨218,36⟩ ⟨1,-2⟩ 3)))
private theorem c_96 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-819200) (475136) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-819200) (475136) (32768) (16384) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-835584) (507904) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨156,54⟩ ⟨5,-6⟩ 6) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,18⟩ ⟨2,-4⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨154,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨124,0⟩ ⟨2,-2⟩ 3)))
private theorem c_99 : checkTwoVarTree true (-49152) (933888) (16384) (16384) (-802816) (507904) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨3,4⟩ ⟨202,6⟩ ⟨4,-5⟩ 3)) (.splitY3 (.leaf ⟨1,1⟩ ⟨184,72⟩ ⟨6,-5⟩ 4) .skip)) (.splitX2 (.leaf ⟨1,2⟩ ⟨158,16⟩ ⟨1,-2⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,22⟩ ⟨3,-3⟩ 3) (.splitY3 (.leaf ⟨1,1⟩ ⟨190,2⟩ ⟨1,-2⟩ 2) (.leaf ⟨3,7⟩ ⟨170,0⟩ ⟨1,-1⟩ 8)))))
private theorem c_100 : checkTwoVarTree true (-16384) (933888) (16384) (16384) (-802816) (507904) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-802816) (507904) (16384) (16384) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX3 t_98 t_101
private theorem c_102 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-819200) (507904) (32768) (16384) t_102 = true := combine_splitX3 (by decide) c_98 c_101
private def t_103 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨164,24⟩ ⟨3,-7⟩ 5) (.splitY2 (.leaf ⟨1,1⟩ ⟨120,0⟩ ⟨2,-5⟩ 4) (.leaf ⟨1,1⟩ ⟨138,0⟩ ⟨2,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨218,64⟩ ⟨5,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨158,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,0⟩ ⟨206,-40⟩ ⟨1,-8⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,-14⟩ ⟨1,-2⟩ 3)))
private theorem c_103 : checkTwoVarTree true (-49152) (966656) (16384) (16384) (-819200) (507904) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,10⟩ ⟨2,-3⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨154,24⟩ ⟨3,-3⟩ 3) .skip) (.leaf ⟨1,1⟩ ⟨150,12⟩ ⟨3,-3⟩ 3))) (.leaf ⟨1,1⟩ ⟨214,2⟩ ⟨2,-3⟩ 4)) (.leaf ⟨1,1⟩ ⟨170,12⟩ ⟨3,-3⟩ 5))
private theorem c_104 : checkTwoVarTree true (-16384) (966656) (16384) (16384) (-819200) (507904) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-819200) (507904) (32768) (16384) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY2 t_102 t_105
private theorem c_106 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-819200) (507904) (32768) (16384) t_106 = true := combine_splitY2 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .splitY3 t_97 t_106
private theorem c_107 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-819200) (491520) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_97 c_106
private def t_108 : TwoVarTree := .splitX2 t_92 t_107
private theorem c_108 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-819200) (491520) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_92 c_107
private def t_109 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨174,-48⟩ ⟨0,-4⟩ 7) (.leaf ⟨1,2⟩ ⟨218,-34⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨218,-74⟩ ⟨2,-4⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨188,6⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨110,0⟩ ⟨0,0⟩ 7)))
private theorem c_109 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-819200) (491520) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨218,-14⟩ ⟨1,-2⟩ 8) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,24⟩ ⟨3,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨170,-90⟩ ⟨0,-2⟩ 4))) (.splitX2 (.leaf ⟨0,1⟩ ⟨200,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨96,0⟩ ⟨0,0⟩ 5)))
private theorem c_110 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-819200) (491520) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-819200) (491520) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY2 t_108 t_111
private theorem c_112 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-819200) (491520) (32768) (32768) t_112 = true := combine_splitY2 (by decide) c_108 c_111
private def t_113 : TwoVarTree := .splitX3 t_81 t_112
private theorem c_113 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-851968) (491520) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_81 c_112
private def t_114 : TwoVarTree := .splitY3 t_58 t_113
private theorem c_114 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-851968) (458752) (65536) (65536) t_114 = true := combine_splitY3 (by decide) c_58 c_113

def s3_tree_81 : TwoVarTree := t_114
theorem s3_cert_81 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-851968) (458752) (65536) (65536) s3_tree_81 = true := c_114

end DualSmale
