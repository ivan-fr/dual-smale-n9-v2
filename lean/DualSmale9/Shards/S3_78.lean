import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-983040) (458752) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-1015808) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨146,0⟩ ⟨4,-8⟩ 4)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨186,-6⟩ ⟨8,-11⟩ 4) (.leaf ⟨1,0⟩ ⟨168,-12⟩ ⟨4,-14⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨3,-8⟩ 5) (.leaf ⟨1,0⟩ ⟨150,0⟩ ⟨5,-11⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨204,38⟩ ⟨14,-15⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip))))
private theorem c_2 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (-950272) (425984) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨142,0⟩ ⟨4,-9⟩ 5) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨150,-4⟩ ⟨4,-9⟩ 3)))) .skip))) .skip)
private theorem c_3 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (-950272) (425984) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-950272) (425984) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-983040) (425984) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-983040) (491520) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-983040) (458752) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨162,-32⟩ ⟨2,-6⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_8 : checkTwoVarTree true (-229376) (999424) (32768) (16384) (-983040) (458752) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨218,-78⟩ ⟨2,-5⟩ 4) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨218,-30⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨218,8⟩ ⟨10,-13⟩ 3)) .skip))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-66⟩ ⟨9,-19⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨218,-34⟩ ⟨9,-16⟩ 4))))
private theorem c_9 : checkTwoVarTree true (-229376) (1032192) (32768) (16384) (-983040) (458752) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (-983040) (458752) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-1015808) (425984) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨184,-8⟩ ⟨4,-6⟩ 4) (.leaf ⟨1,0⟩ ⟨170,-16⟩ ⟨4,-8⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨5,-10⟩ 4) (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨4,-10⟩ 4)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_12 : checkTwoVarTree true (-180224) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨168,4⟩ ⟨3,-6⟩ 3) (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨3,-6⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨156,-12⟩ ⟨4,-10⟩ 4) .skip))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨164,-20⟩ ⟨4,-9⟩ 5) (.leaf ⟨1,0⟩ ⟨184,-32⟩ ⟨3,-6⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨172,-32⟩ ⟨4,-9⟩ 4))))
private theorem c_13 : checkTwoVarTree true (-147456) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-950272) (425984) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-983040) (425984) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨180,-40⟩ ⟨0,-16⟩ 5)) .skip))))
private theorem c_16 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-983040) (491520) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-163840) (999424) (32768) (16384) (-983040) (458752) (65536) (65536) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨218,-54⟩ ⟨2,-5⟩ 5) (.leaf ⟨1,1⟩ ⟨160,-16⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨198,-40⟩ ⟨2,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨156,-16⟩ ⟨2,-4⟩ 5)) (.leaf ⟨1,0⟩ ⟨206,-44⟩ ⟨3,-7⟩ 4)) (.leaf ⟨1,1⟩ ⟨178,-16⟩ ⟨0,0⟩ 5))))
private theorem c_18 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-983040) (425984) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-34⟩ ⟨4,-7⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨218,-50⟩ ⟨7,-16⟩ 3))) (.leaf ⟨1,0⟩ ⟨218,-74⟩ ⟨6,-15⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨214,-54⟩ ⟨5,-11⟩ 3)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨0,0⟩ 6))) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_19 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-983040) (491520) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-163840) (1032192) (32768) (16384) (-983040) (458752) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (-983040) (458752) (65536) (65536) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitX2 t_10 t_21
private theorem c_22 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-983040) (458752) (65536) (65536) t_22 = true := combine_splitX2 (by decide) c_10 c_21
private def t_23 : TwoVarTree := .splitY2 t_7 t_22
private theorem c_23 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-983040) (458752) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_7 c_22
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-1015808) (425984) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-950272) (425984) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-12⟩ ⟨3,-8⟩ 4) (.leaf ⟨1,0⟩ ⟨156,-8⟩ ⟨3,-8⟩ 4))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,-18⟩ ⟨3,-7⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨128,10⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,1⟩ ⟨130,2⟩ ⟨0,-1⟩ 4)) (.leaf ⟨1,1⟩ ⟨128,8⟩ ⟨3,-5⟩ 5)))))
private theorem c_26 : checkTwoVarTree true (-114688) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,16⟩ ⟨2,-8⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,24⟩ ⟨2,-4⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨124,4⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨172,-20⟩ ⟨1,-6⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨146,16⟩ ⟨2,-9⟩ 4) (.leaf ⟨1,1⟩ ⟨124,6⟩ ⟨2,-3⟩ 5)))))
private theorem c_27 : checkTwoVarTree true (-81920) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-98304) (999424) (32768) (16384) (-950272) (425984) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨216,-8⟩ ⟨5,-7⟩ 5) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 5))) (.leaf ⟨1,1⟩ ⟨168,-16⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨192,-32⟩ ⟨2,-7⟩ 5) (.leaf ⟨1,0⟩ ⟨194,-28⟩ ⟨3,-9⟩ 5)) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree true (-98304) (1032192) (32768) (16384) (-950272) (425984) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-950272) (425984) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,8⟩ ⟨1,-7⟩ 4)) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,20⟩ ⟨2,-5⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨176,36⟩ ⟨3,-6⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-5⟩ 6) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-1⟩ 6)))))
private theorem c_31 : checkTwoVarTree true (-49152) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨116,4⟩ ⟨0,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨134,10⟩ ⟨2,-4⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,-2⟩ ⟨1,-3⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-2⟩ 4) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨150,6⟩ ⟨3,-6⟩ 2))))))
private theorem c_32 : checkTwoVarTree true (-16384) (999424) (16384) (16384) (-950272) (425984) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-32768) (999424) (32768) (16384) (-950272) (425984) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨194,40⟩ ⟨5,-7⟩ 5) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨144,-16⟩ ⟨1,-1⟩ 8))) (.splitY3 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitX3 (.leaf ⟨1,0⟩ ⟨218,16⟩ ⟨4,-7⟩ 3) (.leaf ⟨1,2⟩ ⟨200,-8⟩ ⟨0,-1⟩ 5)))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨190,4⟩ ⟨2,-7⟩ 5) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨192,8⟩ ⟨3,-7⟩ 3))) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_34 : checkTwoVarTree true (-32768) (1032192) (32768) (16384) (-950272) (425984) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-950272) (425984) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_30 t_35
private theorem c_36 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-950272) (425984) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitY2 t_25 t_36
private theorem c_37 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-950272) (425984) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_25 c_36
private def t_38 : TwoVarTree := .splitX3 t_24 t_37
private theorem c_38 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-983040) (425984) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_24 c_37
private def t_39 : TwoVarTree := .skip
private theorem c_39 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-983040) (491520) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨162,2⟩ ⟨2,-4⟩ 5)) .skip) (.leaf ⟨1,1⟩ ⟨168,-16⟩ ⟨0,0⟩ 8)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨156,0⟩ ⟨1,-1⟩ 5)) .skip) (.leaf ⟨1,0⟩ ⟨218,-58⟩ ⟨3,-9⟩ 4)))))
private theorem c_40 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-983040) (491520) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨196,-36⟩ ⟨1,-7⟩ 4)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨218,20⟩ ⟨5,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨178,-32⟩ ⟨2,-8⟩ 7))) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨1,2⟩ ⟨156,0⟩ ⟨0,-1⟩ 4))) .skip) (.leaf ⟨1,0⟩ ⟨218,-18⟩ ⟨3,-7⟩ 4)))))
private theorem c_41 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-983040) (491520) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-983040) (491520) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-983040) (491520) (65536) (32768) t_43 = true := combine_splitY2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitY3 t_38 t_43
private theorem c_44 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-983040) (458752) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .splitX2 t_23 t_44
private theorem c_45 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-983040) (458752) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_23 c_44
private def t_46 : TwoVarTree := .splitY2 t_0 t_45
private theorem c_46 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-983040) (458752) (65536) (65536) t_46 = true := combine_splitY2 (by decide) c_0 c_45

def s3_tree_78 : TwoVarTree := t_46
theorem s3_cert_78 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-983040) (458752) (65536) (65536) s3_tree_78 = true := c_46

end DualSmale
