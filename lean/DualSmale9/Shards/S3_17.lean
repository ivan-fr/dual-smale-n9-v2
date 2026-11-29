import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨158,-18⟩ 5) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨1,-8⟩ ⟨176,-16⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨164,-32⟩ 6)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨128,0⟩ 6)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨126,0⟩ 6))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨142,0⟩ 5)))))
private theorem c_0 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-98304) (999424) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨188,-10⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨128,0⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨116,2⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,0⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨138,0⟩ 6)))
private theorem c_1 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-114688) (999424) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨146,0⟩ 6) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨140,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨156,0⟩ 4))) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨164,0⟩ 8))
private theorem c_2 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-81920) (999424) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-98304) (999424) (32768) (16384) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-98304) (999424) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨132,0⟩ 7)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-12⟩ ⟨136,0⟩ 7))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨132,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,-8⟩ ⟨176,-32⟩ 3)))))
private theorem c_5 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-98304) (999424) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨200,-6⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨168,-40⟩ 4) (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨212,20⟩ 3))) (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨214,-2⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,-8⟩ ⟨184,-48⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 8)) (.leaf ⟨1,0⟩ ⟨0,-4⟩ ⟨184,-52⟩ 5)))
private theorem c_6 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-98304) (999424) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-98304) (999424) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-98304) (999424) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,-4⟩ ⟨184,-44⟩ 3)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,0⟩ 5))) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨156,0⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨150,0⟩ 8) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨166,0⟩ 7) .skip) (.leafQ3 6)))
private theorem c_9 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-98304) (1032192) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨192,-16⟩ 6) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨148,0⟩ 7)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,-8⟩ ⟨184,-32⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_10 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-98304) (1032192) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-4⟩ ⟨186,-20⟩ 6)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨2,-4⟩ ⟨218,-10⟩ 3)))
private theorem c_11 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-98304) (1032192) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-98304) (1032192) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-98304) (1032192) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-98304) (1015808) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨160,16⟩ 6) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨126,0⟩ 4))) (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨136,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨136,0⟩ 6))) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨132,-8⟩ 6) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨136,-4⟩ 7)) (.leaf ⟨1,0⟩ ⟨-3,-7⟩ ⟨176,-46⟩ 5)))
private theorem c_15 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (-32768) (999424) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 6)) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨208,6⟩ 4)) (.splitY3 (.leafQ3 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨170,-24⟩ 6)))
private theorem c_16 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (-32768) (999424) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-32768) (999424) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨128,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨128,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨1,-8⟩ ⟨184,-10⟩ 6)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨150,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨2,-7⟩ ⟨152,16⟩ 7))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨128,0⟩ 4) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨152,-16⟩ 3))) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨176,-8⟩ 4)))))
private theorem c_18 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-32768) (999424) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨196,24⟩ 5) (.splitY2 (.leafQ3 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨158,0⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-2⟩ ⟨190,16⟩ 5)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,-4⟩ ⟨184,-28⟩ 5) (.splitY2 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨1,-4⟩ ⟨204,-6⟩ 4))))
private theorem c_19 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-32768) (999424) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-32768) (999424) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-32768) (999424) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨154,0⟩ 6) (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨194,-18⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨164,-16⟩ 5) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨142,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨-3,-8⟩ ⟨204,-70⟩ 4))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_22 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (-32768) (1032192) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨142,0⟩ 6)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 8))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨-1,-4⟩ ⟨192,-64⟩ 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,-4⟩ ⟨192,-56⟩ 3)))))
private theorem c_23 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (-32768) (1032192) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨154,-26⟩ 7) (.splitY3 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨2,-2⟩ ⟨218,6⟩ 3)))
private theorem c_24 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (-32768) (1032192) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (-32768) (1032192) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-32768) (1032192) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitY3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-32768) (1015808) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitX3 t_14 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (-65536) (1015808) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_14 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) .skip)) .skip))
private theorem c_29 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (-65536) (1015808) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (-65536) (1015808) (65536) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-98304) (999424) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,-8⟩ ⟨170,-48⟩ 4) (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨212,6⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨7,-12⟩ ⟨194,-10⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨132,0⟩ 6))) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨128,0⟩ 6) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨148,0⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨218,2⟩ 3))))
private theorem c_32 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-114688) (999424) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨180,-14⟩ 3) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨156,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨186,-16⟩ 5)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 7))
private theorem c_33 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-81920) (999424) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-98304) (999424) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-98304) (999424) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-18⟩ ⟨194,-44⟩ 6) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨3,-17⟩ ⟨180,-56⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨148,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨1,-15⟩ ⟨192,-56⟩ 5))) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨3,-10⟩ ⟨184,-22⟩ 5) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-2⟩ ⟨136,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨4,-11⟩ ⟨204,-16⟩ 7))))
private theorem c_36 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-98304) (999424) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-98304) (999424) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨218,-10⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨168,-16⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-8⟩ ⟨212,-40⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_38 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-98304) (1032192) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨168,-16⟩ 8)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨1,0⟩ ⟨1,-5⟩ ⟨216,-72⟩ 4))))
private theorem c_39 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-98304) (1032192) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-98304) (1032192) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-98304) (1015808) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .skip
private theorem c_42 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (-32768) (999424) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨148,0⟩ 8) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨206,14⟩ 5))
private theorem c_43 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-49152) (999424) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-5⟩ ⟨134,0⟩ 5) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨124,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨2,-3⟩ ⟨188,-10⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨174,-2⟩ 3) (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨142,0⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨142,0⟩ 3))))
private theorem c_44 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-16384) (991232) (16384) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨154,-26⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨148,0⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨142,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨162,0⟩ 5)))
private theorem c_45 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-16384) (1007616) (16384) (8192) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-16384) (999424) (16384) (16384) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (-32768) (999424) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitX2 t_42 t_47
private theorem c_48 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-32768) (999424) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨1,-8⟩ ⟨180,-32⟩ 5) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨156,0⟩ 5))) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨8,-11⟩ ⟨176,32⟩ 6) (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨162,0⟩ 7)) (.leaf ⟨1,0⟩ ⟨9,-15⟩ ⟨192,48⟩ 4)))))
private theorem c_49 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-32768) (999424) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-32768) (999424) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨212,20⟩ 3) (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨184,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨218,28⟩ 4)) (.splitY2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leafQ3 7))) (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-6⟩ ⟨214,2⟩ 4) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_51 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (-32768) (1032192) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨5,-7⟩ ⟨218,18⟩ 3) (.leaf ⟨1,1⟩ ⟨2,-8⟩ ⟨176,-32⟩ 7))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨216,-10⟩ 3)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨0,-1⟩ ⟨186,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨3,-7⟩ ⟨218,-18⟩ 4))))
private theorem c_52 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (-32768) (1032192) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-32768) (1032192) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-32768) (1015808) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitX3 t_41 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (-65536) (1015808) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_41 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-5⟩ ⟨218,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨218,6⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨1,-2⟩ ⟨154,-50⟩ 4) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨180,-16⟩ 7))) .skip)
private theorem c_56 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-98304) (999424) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨9,-10⟩ ⟨218,38⟩ 4) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨4,-7⟩ ⟨218,-10⟩ 5) (.leaf ⟨1,1⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_57 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-98304) (999424) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-98304) (999424) (32768) (16384) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 5)) .skip))
private theorem c_59 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-98304) (1032192) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-98304) (1015808) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨218,6⟩ 4) (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨218,6⟩ 4)) (.splitY3 (.leaf ⟨1,1⟩ ⟨0,-2⟩ ⟨190,-6⟩ 5) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨202,-6⟩ 4))) .skip)
private theorem c_61 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (-32768) (999424) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨1,-6⟩ ⟨200,-64⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,-1⟩ ⟨204,-76⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨208,30⟩ 4)) (.leaf ⟨1,1⟩ ⟨0,-1⟩ ⟨134,-6⟩ 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_62 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (-32768) (999424) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-32768) (999424) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨138,-6⟩ 7) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 5)) .skip))
private theorem c_64 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-32768) (1032192) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-32768) (1015808) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX3 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (-65536) (1015808) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_60 c_65
private def t_67 : TwoVarTree := .splitX2 t_55 t_66
private theorem c_67 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (-65536) (1015808) (65536) (32768) t_67 = true := combine_splitX2 (by decide) c_55 c_66
private def t_68 : TwoVarTree := .splitY2 t_30 t_67
private theorem c_68 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-65536) (1015808) (65536) (32768) t_68 = true := combine_splitY2 (by decide) c_30 c_67

def s3_tree_17 : TwoVarTree := t_68
theorem s3_cert_17 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (-65536) (1015808) (65536) (32768) s3_tree_17 = true := c_68

end DualSmale
