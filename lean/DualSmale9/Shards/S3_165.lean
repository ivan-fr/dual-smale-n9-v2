import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_0 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-131072) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨16,0⟩ ⟨53,-36⟩ ⟨0,0⟩ 1) .skip)) (.leaf ⟨128,0⟩ ⟨109,-66⟩ ⟨0,0⟩ 5)))))
private theorem c_1 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-229376) (950272) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.leaf ⟨208,4⟩ ⟨2,-1⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨107,-70⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨53,-36⟩ ⟨0,0⟩ 3)) (.leaf ⟨56,0⟩ ⟨182,-101⟩ ⟨0,0⟩ 2)))))
private theorem c_2 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-163840) (950272) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-196608) (950272) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))))) .skip))))
private theorem c_4 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-196608) (1015808) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-196608) (983040) (65536) (65536) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_6 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-65536) (950272) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨13,5⟩ ⟨160,-16⟩ ⟨0,0⟩ 1))))) (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨13,5⟩ ⟨176,-40⟩ ⟨0,0⟩ 1)) (.splitX2 .skip (.leaf ⟨13,5⟩ ⟨152,0⟩ ⟨0,0⟩ 1))) (.splitX3 (.leaf ⟨1,1⟩ ⟨40,8⟩ ⟨0,0⟩ 5) (.leaf ⟨13,6⟩ ⟨176,-32⟩ ⟨0,0⟩ 3))))) .skip)))
private theorem c_7 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-98304) (1015808) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨113,-61⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨113,-60⟩ ⟨0,0⟩ 3)))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨13,5⟩ ⟨176,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨13,5⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,6⟩ ⟨144,0⟩ ⟨0,0⟩ 4)))) .skip)))
private theorem c_8 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-32768) (1015808) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-65536) (1015808) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY3 t_6 t_9
private theorem c_10 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-65536) (983040) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitX3 t_5 t_10
private theorem c_11 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-131072) (983040) (131072) (65536) t_11 = true := combine_splitX3 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY3 t_0 t_11
private theorem c_12 : checkTwoVarTree true (851968) (327680) (65536) (65536) (-131072) (917504) (131072) (131072) t_12 = true := combine_splitY3 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-131072) (851968) (131072) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,2⟩ ⟨56,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) .skip) (.leaf ⟨29,8⟩ ⟨168,0⟩ ⟨0,0⟩ 3))))
private theorem c_14 : checkTwoVarTree true (950272) (278528) (32768) (16384) (-196608) (983040) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨28,1⟩ ⟨34,-11⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨14,7⟩ ⟨200,0⟩ ⟨0,0⟩ 3)) .skip)) (.leaf ⟨14,5⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,2⟩ ⟨112,-16⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨10,5⟩ ⟨184,-8⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨14,5⟩ ⟨96,0⟩ ⟨0,0⟩ 2))))
private theorem c_15 : checkTwoVarTree true (950272) (311296) (32768) (16384) (-196608) (983040) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (950272) (294912) (32768) (32768) (-196608) (983040) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY2 .skip (.leaf ⟨11,4⟩ ⟨176,0⟩ ⟨0,0⟩ 3))
private theorem c_17 : checkTwoVarTree true (1015808) (294912) (32768) (32768) (-196608) (983040) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-196608) (983040) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1) .skip) (.leaf ⟨48,0⟩ ⟨193,-67⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 1) .skip) (.leaf ⟨56,0⟩ ⟨185,-63⟩ ⟨0,0⟩ 3))))
private theorem c_19 : checkTwoVarTree true (950272) (278528) (32768) (16384) (-65536) (983040) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨30,-11⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨29,9⟩ ⟨128,-16⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨29,10⟩ ⟨144,-12⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨29,7⟩ ⟨148,-16⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨51,25⟩ ⟨120,8⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨72,0⟩ ⟨181,-76⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨29,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_20 : checkTwoVarTree true (950272) (311296) (32768) (16384) (-65536) (983040) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (950272) (294912) (32768) (32768) (-65536) (983040) (65536) (65536) t_21 = true := combine_splitY2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 .skip (.leaf ⟨11,4⟩ ⟨176,0⟩ ⟨0,0⟩ 4))
private theorem c_22 : checkTwoVarTree true (1015808) (294912) (32768) (32768) (-65536) (983040) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-65536) (983040) (65536) (65536) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_18 t_23
private theorem c_24 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-131072) (983040) (131072) (65536) t_24 = true := combine_splitX3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitY3 t_13 t_24
private theorem c_25 : checkTwoVarTree true (983040) (294912) (65536) (32768) (-131072) (917504) (131072) (131072) t_25 = true := combine_splitY3 (by decide) c_13 c_24
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_26 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-131072) (851968) (131072) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨58,-27⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨6,3⟩ ⟨200,-4⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨2,1⟩ ⟨204,-4⟩ ⟨0,0⟩ 5) .skip)) (.leaf ⟨14,5⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,5⟩ ⟨200,-16⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨14,5⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨14,5⟩ ⟨96,0⟩ ⟨0,0⟩ 2))))
private theorem c_27 : checkTwoVarTree true (950272) (344064) (32768) (16384) (-196608) (983040) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨52,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨104,-4⟩ ⟨130,-57⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,3⟩ ⟨204,4⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨2,1⟩ ⟨204,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,3⟩ ⟨56,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,5⟩ ⟨144,-4⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨3,1⟩ ⟨148,-32⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,3⟩ ⟨44,0⟩ ⟨0,0⟩ 2))))
private theorem c_28 : checkTwoVarTree true (950272) (376832) (32768) (16384) (-196608) (983040) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (950272) (360448) (32768) (32768) (-196608) (983040) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.leaf ⟨11,5⟩ ⟨176,8⟩ ⟨0,0⟩ 2) (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 2))
private theorem c_30 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (-196608) (983040) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-196608) (983040) (65536) (65536) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.leaf ⟨27,10⟩ ⟨16,0⟩ ⟨0,0⟩ 2)
private theorem c_32 : checkTwoVarTree true (950272) (344064) (32768) (16384) (-65536) (950272) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨29,10⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨28,11⟩ ⟨148,0⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨14,5⟩ ⟨76,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨90,-37⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨29,11⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨12,5⟩ ⟨212,-32⟩ ⟨0,0⟩ 1)) (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨200,-32⟩ ⟨0,0⟩ 1))))) (.leaf ⟨29,10⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_33 : checkTwoVarTree true (950272) (344064) (32768) (16384) (-65536) (1015808) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (950272) (344064) (32768) (16384) (-65536) (983040) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.leaf ⟨139,55⟩ ⟨128,0⟩ ⟨0,0⟩ 2)
private theorem c_35 : checkTwoVarTree true (950272) (376832) (32768) (16384) (-65536) (950272) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨28,11⟩ ⟨144,-4⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨5,3⟩ ⟨204,8⟩ ⟨0,-2⟩ 4) (.leaf ⟨2,1⟩ ⟨200,-28⟩ ⟨0,0⟩ 4))) (.leaf ⟨7,3⟩ ⟨148,-32⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,3⟩ ⟨40,0⟩ ⟨0,0⟩ 2))
private theorem c_36 : checkTwoVarTree true (950272) (376832) (32768) (16384) (-98304) (1015808) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨29,11⟩ ⟨104,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨2,1⟩ ⟨200,-28⟩ ⟨0,0⟩ 5) (.splitX2 .skip (.leaf ⟨14,5⟩ ⟨180,-24⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨29,12⟩ ⟨106,0⟩ ⟨0,0⟩ 1) (.leaf ⟨7,3⟩ ⟨148,-24⟩ ⟨0,0⟩ 4))) (.leaf ⟨29,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_37 : checkTwoVarTree true (950272) (376832) (32768) (16384) (-32768) (1015808) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (950272) (376832) (32768) (16384) (-65536) (1015808) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (950272) (376832) (32768) (16384) (-65536) (983040) (65536) (65536) t_39 = true := combine_splitY3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY2 t_34 t_39
private theorem c_40 : checkTwoVarTree true (950272) (360448) (32768) (32768) (-65536) (983040) (65536) (65536) t_40 = true := combine_splitY2 (by decide) c_34 c_39
private def t_41 : TwoVarTree := (.splitY2 (.leaf ⟨11,5⟩ ⟨176,8⟩ ⟨0,0⟩ 3) (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 2))
private theorem c_41 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (-65536) (983040) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-65536) (983040) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX3 t_31 t_42
private theorem c_43 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-131072) (983040) (131072) (65536) t_43 = true := combine_splitX3 (by decide) c_31 c_42
private def t_44 : TwoVarTree := .splitY3 t_26 t_43
private theorem c_44 : checkTwoVarTree true (983040) (360448) (65536) (32768) (-131072) (917504) (131072) (131072) t_44 = true := combine_splitY3 (by decide) c_26 c_43
private def t_45 : TwoVarTree := .splitY2 t_25 t_44
private theorem c_45 : checkTwoVarTree true (983040) (327680) (65536) (65536) (-131072) (917504) (131072) (131072) t_45 = true := combine_splitY2 (by decide) c_25 c_44
private def t_46 : TwoVarTree := .splitX2 t_12 t_45
private theorem c_46 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-131072) (917504) (131072) (131072) t_46 = true := combine_splitX2 (by decide) c_12 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨126,-4⟩ ⟨111,-64⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_47 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-131072) (851968) (131072) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨28,37⟩ ⟨188,16⟩ ⟨0,-2⟩ 3))) (.leaf ⟨128,0⟩ ⟨97,-83⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_48 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-229376) (950272) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨19,0⟩ ⟨50,-40⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_49 : checkTwoVarTree true (819200) (409600) (32768) (16384) (-163840) (950272) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨44,0⟩ ⟨94,-87⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨54,0⟩ ⟨165,-160⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨26,13⟩ ⟨124,-16⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨168,24⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,7⟩ ⟨67,-4⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨7,10⟩ ⟨200,32⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨176,-32⟩ ⟨0,0⟩ 2))))))
private theorem c_50 : checkTwoVarTree true (819200) (442368) (32768) (16384) (-163840) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-163840) (950272) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-196608) (950272) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨27,12⟩ ⟨144,-16⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨27,13⟩ ⟨136,-16⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,11⟩ ⟨200,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨13,6⟩ ⟨120,0⟩ ⟨0,0⟩ 3))
private theorem c_53 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-229376) (950272) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨105,-73⟩ ⟨0,0⟩ 4) (.leaf ⟨13,6⟩ ⟨160,-18⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,3⟩ ⟨31,-2⟩ ⟨0,0⟩ 2))
private theorem c_54 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-163840) (950272) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-196608) (950272) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨27,13⟩ ⟨136,-16⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨2,2⟩ ⟨52,5⟩ ⟨0,0⟩ 2))) (.leaf ⟨2,2⟩ ⟨53,3⟩ ⟨0,0⟩ 6)) (.leaf ⟨13,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨13,6⟩ ⟨124,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨28,15⟩ ⟨132,0⟩ ⟨0,0⟩ 1)))
private theorem c_56 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-196608) (950272) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-196608) (950272) (65536) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_52 t_57
private theorem c_58 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-196608) (950272) (65536) (32768) t_58 = true := combine_splitX2 (by decide) c_52 c_57
private def t_59 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip))) (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,3⟩ ⟨212,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,3⟩ ⟨212,44⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨106,24⟩ ⟨0,0⟩ 2)) .skip)))))
private theorem c_59 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-229376) (1015808) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,4⟩ ⟨204,40⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨1,1⟩ ⟨102,22⟩ ⟨0,0⟩ 8) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨0,-1⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨51,11⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨3,2⟩ ⟨100,20⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))))))
private theorem c_60 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-163840) (1015808) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-196608) (1015808) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_58 t_61
private theorem c_62 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-196608) (983040) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_58 c_61
private def t_63 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨64,6⟩ ⟨0,0⟩ ⟨0,-3⟩ 2) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨32,0⟩ ⟨51,-39⟩ ⟨0,0⟩ 1) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨101,-78⟩ ⟨0,0⟩ 3))))) (.splitX2 (.splitY3 (.leaf ⟨16,2⟩ ⟨0,0⟩ ⟨0,-1⟩ 2) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,4⟩ ⟨14,-9⟩ ⟨-2,-8⟩ 2) (.leaf ⟨128,0⟩ ⟨102,-77⟩ ⟨0,0⟩ 5)))))
private theorem c_63 : checkTwoVarTree true (819200) (409600) (32768) (16384) (-65536) (950272) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨51,14⟩ ⟨0,0⟩ ⟨0,-4⟩ 3) .skip) (.splitY3 (.leaf ⟨25,14⟩ ⟨112,-16⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨128,-99⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨6,3⟩ ⟨76,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨32,0⟩ ⟨25,-20⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨46,33⟩ ⟨160,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨120,-16⟩ ⟨0,0⟩ 1)) (.leaf ⟨12,7⟩ ⟨148,0⟩ ⟨0,0⟩ 4)))))
private theorem c_64 : checkTwoVarTree true (819200) (442368) (32768) (16384) (-98304) (950272) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨27,6⟩ ⟨0,0⟩ ⟨0,-2⟩ 2) .skip) (.splitY3 (.leaf ⟨48,0⟩ ⟨100,-85⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨68,0⟩ ⟨109,-80⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨6,3⟩ ⟨56,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨6,3⟩ ⟨47,-5⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨46,33⟩ ⟨124,0⟩ ⟨0,0⟩ 1) (.leaf ⟨12,7⟩ ⟨104,0⟩ ⟨0,0⟩ 4))))
private theorem c_65 : checkTwoVarTree true (819200) (442368) (32768) (16384) (-32768) (950272) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (819200) (442368) (32768) (16384) (-65536) (950272) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitY2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-65536) (950272) (65536) (32768) t_67 = true := combine_splitY2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨27,12⟩ ⟨136,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨25,11⟩ ⟨74,-4⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨64,0⟩ ⟨178,-107⟩ ⟨0,0⟩ 2) (.leaf ⟨52,0⟩ ⟨93,-49⟩ ⟨0,0⟩ 1))) (.splitX3 (.splitX2 (.leaf ⟨27,13⟩ ⟨128,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨28,15⟩ ⟨94,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨27,15⟩ ⟨104,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨39,27⟩ ⟨112,16⟩ ⟨0,0⟩ 1))))
private theorem c_68 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-65536) (950272) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-65536) (950272) (65536) (32768) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .skip
private theorem c_70 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-98304) (1015808) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨208,-40⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨13,6⟩ ⟨164,-28⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_71 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-98304) (1015808) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,6⟩ ⟨212,28⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨3,3⟩ ⟨106,18⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨4,4⟩ ⟨106,9⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨23,6⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_72 : checkTwoVarTree true (868352) (442368) (16384) (16384) (-98304) (1015808) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨152,-14⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,7⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨106,28⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))))
private theorem c_73 : checkTwoVarTree true (901120) (442368) (16384) (16384) (-98304) (1015808) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-98304) (1015808) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY2 t_71 t_74
private theorem c_75 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-98304) (1015808) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := .splitX2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-98304) (1015808) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := .skip
private theorem c_77 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-32768) (1015808) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨124,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨13,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_78 : checkTwoVarTree true (884736) (409600) (32768) (16384) (-32768) (1015808) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨192,-46⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨13,6⟩ ⟨168,-24⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨176,-14⟩ ⟨0,0⟩ 1)) (.splitX2 .skip (.leaf ⟨13,7⟩ ⟨136,-16⟩ ⟨0,0⟩ 1))) .skip))
private theorem c_79 : checkTwoVarTree true (868352) (442368) (16384) (16384) (-32768) (1015808) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,6⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨5,2⟩ ⟨200,-52⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,7⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨50,19⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨4,4⟩ ⟨108,25⟩ ⟨0,0⟩ 2)))))
private theorem c_80 : checkTwoVarTree true (901120) (442368) (16384) (16384) (-32768) (1015808) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (884736) (442368) (32768) (16384) (-32768) (1015808) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY2 t_78 t_81
private theorem c_82 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-32768) (1015808) (32768) (32768) t_82 = true := combine_splitY2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitX2 t_77 t_82
private theorem c_83 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-32768) (1015808) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .splitX3 t_76 t_83
private theorem c_84 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-65536) (1015808) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_76 c_83
private def t_85 : TwoVarTree := .splitY3 t_69 t_84
private theorem c_85 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-65536) (983040) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_69 c_84
private def t_86 : TwoVarTree := .splitX3 t_62 t_85
private theorem c_86 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-131072) (983040) (131072) (65536) t_86 = true := combine_splitX3 (by decide) c_62 c_85
private def t_87 : TwoVarTree := .splitY3 t_47 t_86
private theorem c_87 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-131072) (917504) (131072) (131072) t_87 = true := combine_splitY3 (by decide) c_47 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨93,-88⟩ ⟨0,0⟩ 3) (.leaf ⟨45,30⟩ ⟨116,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨117,83⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨90,-91⟩ ⟨0,0⟩ 3) (.leaf ⟨72,0⟩ ⟨144,-101⟩ ⟨0,0⟩ 2)))) (.leaf ⟨65,39⟩ ⟨124,2⟩ ⟨0,0⟩ 4))
private theorem c_88 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-196608) (851968) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨144,-16⟩ ⟨102,-77⟩ ⟨0,0⟩ 1))
private theorem c_89 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-65536) (851968) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-131072) (851968) (131072) (65536) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨6,11⟩ ⟨120,16⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,7⟩ ⟨56,-16⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,4⟩ ⟨68,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨12,7⟩ ⟨120,-28⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_91 : checkTwoVarTree true (802816) (475136) (16384) (16384) (-229376) (950272) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨152,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨6,13⟩ ⟨200,40⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨12,7⟩ ⟨124,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨104,4⟩ ⟨0,0⟩ 2)) (.leaf ⟨6,13⟩ ⟨164,28⟩ ⟨0,0⟩ 5))))
private theorem c_92 : checkTwoVarTree true (835584) (475136) (16384) (16384) (-229376) (950272) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-229376) (950272) (32768) (32768) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨70,-18⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨12,9⟩ ⟨122,6⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨67,-4⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨12,7⟩ ⟨176,-32⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨26,17⟩ ⟨142,2⟩ ⟨0,0⟩ 1) (.leaf ⟨7,12⟩ ⟨160,40⟩ ⟨0,0⟩ 4))))
private theorem c_94 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-163840) (950272) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-196608) (950272) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,6⟩ ⟨96,-8⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨3,2⟩ ⟨33,-6⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨116,-32⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨120,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨5,14⟩ ⟨176,16⟩ ⟨0,0⟩ 4) (.leaf ⟨7,12⟩ ⟨164,16⟩ ⟨0,0⟩ 2))) (.leaf ⟨7,13⟩ ⟨160,16⟩ ⟨0,0⟩ 3)))
private theorem c_96 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-229376) (950272) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨12,7⟩ ⟨98,-8⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨8,7⟩ ⟨100,-20⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨6,5⟩ ⟨47,1⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨144,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,8⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) (.splitY2 (.leaf ⟨12,7⟩ ⟨160,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨6,4⟩ ⟨64,-7⟩ ⟨0,0⟩ 2)))
private theorem c_97 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-163840) (950272) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-196608) (950272) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY2 t_95 t_98
private theorem c_99 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-196608) (950272) (65536) (32768) t_99 = true := combine_splitY2 (by decide) c_95 c_98
private def t_100 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨200,16⟩ ⟨2,-2⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨35,3⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))))) .skip))
private theorem c_100 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-196608) (1015808) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-196608) (983040) (65536) (65536) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨19,1⟩ ⟨0,0⟩ 3) (.leaf ⟨2,2⟩ ⟨35,5⟩ ⟨0,0⟩ 2)) (.leaf ⟨13,7⟩ ⟨104,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨13,7⟩ ⟨104,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨64,0⟩ ⟨0,0⟩ 1)))
private theorem c_102 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-196608) (950272) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨200,24⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨2,3⟩ ⟨212,36⟩ ⟨0,0⟩ 3)))
private theorem c_103 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-229376) (1015808) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,10⟩ ⟨192,2⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨196,-36⟩ ⟨0,0⟩ 2) (.leaf ⟨0,1⟩ ⟨208,36⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,5⟩ ⟨208,44⟩ ⟨0,0⟩ 3)))
private theorem c_104 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-163840) (1015808) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-196608) (1015808) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY3 t_102 t_105
private theorem c_106 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-196608) (983040) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_102 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨104,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨13,7⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,7⟩ ⟨72,0⟩ ⟨0,0⟩ 1)))
private theorem c_107 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-196608) (950272) (65536) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,3⟩ ⟨212,-20⟩ ⟨0,-2⟩ 6) (.leaf ⟨3,3⟩ ⟨212,-28⟩ ⟨0,0⟩ 3)) .skip)) (.leaf ⟨4,3⟩ ⟨200,44⟩ ⟨0,0⟩ 3))
private theorem c_108 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-229376) (1015808) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,9⟩ ⟨212,-10⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨7,9⟩ ⟨200,4⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨8,5⟩ ⟨212,0⟩ ⟨0,0⟩ 3))
private theorem c_109 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-163840) (1015808) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-196608) (1015808) (65536) (32768) t_110 = true := combine_splitX3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY3 t_107 t_110
private theorem c_111 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-196608) (983040) (65536) (65536) t_111 = true := combine_splitY3 (by decide) c_107 c_110
private def t_112 : TwoVarTree := .splitY2 t_106 t_111
private theorem c_112 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-196608) (983040) (65536) (65536) t_112 = true := combine_splitY2 (by decide) c_106 c_111
private def t_113 : TwoVarTree := .splitX2 t_101 t_112
private theorem c_113 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-196608) (983040) (65536) (65536) t_113 = true := combine_splitX2 (by decide) c_101 c_112
private def t_114 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,14⟩ ⟨114,-16⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨25,15⟩ ⟨128,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨4,3⟩ ⟨72,-16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨120,-28⟩ ⟨0,0⟩ 2))))) (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨81,-55⟩ ⟨0,0⟩ 1) (.leaf ⟨12,7⟩ ⟨152,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨12,7⟩ ⟨108,-4⟩ ⟨0,0⟩ 3)))
private theorem c_114 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-98304) (950272) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨72,0⟩ ⟨159,-134⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨72,0⟩ ⟨170,-141⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨112,-16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨12,7⟩ ⟨88,-16⟩ ⟨0,0⟩ 1))))) (.splitY2 (.leaf ⟨12,7⟩ ⟨84,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨80,0⟩ ⟨0,0⟩ 2)))
private theorem c_115 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-32768) (950272) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX3 t_114 t_115
private theorem c_116 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-65536) (950272) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,17⟩ ⟨126,-8⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨124,32⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,12⟩ ⟨116,32⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨25,20⟩ ⟨140,4⟩ ⟨0,0⟩ 1) (.leaf ⟨3,2⟩ ⟨36,-6⟩ ⟨0,0⟩ 6))) (.leaf ⟨12,7⟩ ⟨104,0⟩ ⟨0,0⟩ 3))
private theorem c_117 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-98304) (950272) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨25,19⟩ ⟨106,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨12,7⟩ ⟨92,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨138,2⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨25,18⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨3,2⟩ ⟨32,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨12,7⟩ ⟨78,0⟩ ⟨0,0⟩ 2))
private theorem c_118 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-32768) (950272) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX3 t_117 t_118
private theorem c_119 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-65536) (950272) (65536) (32768) t_119 = true := combine_splitX3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY2 t_116 t_119
private theorem c_120 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-65536) (950272) (65536) (32768) t_120 = true := combine_splitY2 (by decide) c_116 c_119
private def t_121 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨2,2⟩ ⟨50,-17⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,11⟩ ⟨182,10⟩ ⟨0,0⟩ 5))))) .skip)
private theorem c_121 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-98304) (1015808) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨192,16⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨124,16⟩ ⟨0,0⟩ 2))))) (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨140,8⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,13⟩ ⟨132,32⟩ ⟨0,0⟩ 2))) (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))) .skip)
private theorem c_122 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-32768) (1015808) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitX3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-65536) (1015808) (65536) (32768) t_123 = true := combine_splitX3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .splitY3 t_120 t_123
private theorem c_124 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-65536) (983040) (65536) (65536) t_124 = true := combine_splitY3 (by decide) c_120 c_123
private def t_125 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨68,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨14,7⟩ ⟨51,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨27,16⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,1⟩ ⟨6,0⟩ ⟨0,0⟩ 1)))
private theorem c_125 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-65536) (950272) (65536) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨2,3⟩ ⟨52,4⟩ ⟨0,0⟩ 4) (.leaf ⟨2,3⟩ ⟨47,12⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨7,12⟩ ⟨176,48⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨53,1⟩ ⟨0,0⟩ 5)) (.leaf ⟨8,9⟩ ⟨212,28⟩ ⟨0,0⟩ 3)))
private theorem c_126 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-98304) (1015808) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨168,-16⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨13,7⟩ ⟨144,-14⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.leaf ⟨4,4⟩ ⟨109,2⟩ ⟨0,0⟩ 6)) (.leaf ⟨8,9⟩ ⟨188,64⟩ ⟨0,0⟩ 4)))
private theorem c_127 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-32768) (1015808) (32768) (32768) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitX3 t_126 t_127
private theorem c_128 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-65536) (1015808) (65536) (32768) t_128 = true := combine_splitX3 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitY3 t_125 t_128
private theorem c_129 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-65536) (983040) (65536) (65536) t_129 = true := combine_splitY3 (by decide) c_125 c_128
private def t_130 : TwoVarTree := (.splitX3 (.leaf ⟨27,15⟩ ⟨128,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨27,15⟩ ⟨104,0⟩ ⟨0,0⟩ 3))
private theorem c_130 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-65536) (950272) (65536) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,9⟩ ⟨156,44⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨13,8⟩ ⟨184,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨8,5⟩ ⟨184,24⟩ ⟨0,0⟩ 4))
private theorem c_131 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-98304) (1015808) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨13,7⟩ ⟨128,-14⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨13,8⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨7,5⟩ ⟨208,-8⟩ ⟨0,0⟩ 2))))) (.leaf ⟨8,5⟩ ⟨160,20⟩ ⟨0,0⟩ 5))
private theorem c_132 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-32768) (1015808) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-65536) (1015808) (65536) (32768) t_133 = true := combine_splitX3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitY3 t_130 t_133
private theorem c_134 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-65536) (983040) (65536) (65536) t_134 = true := combine_splitY3 (by decide) c_130 c_133
private def t_135 : TwoVarTree := .splitY2 t_129 t_134
private theorem c_135 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-65536) (983040) (65536) (65536) t_135 = true := combine_splitY2 (by decide) c_129 c_134
private def t_136 : TwoVarTree := .splitX2 t_124 t_135
private theorem c_136 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-65536) (983040) (65536) (65536) t_136 = true := combine_splitX2 (by decide) c_124 c_135
private def t_137 : TwoVarTree := .splitX3 t_113 t_136
private theorem c_137 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-131072) (983040) (131072) (65536) t_137 = true := combine_splitX3 (by decide) c_113 c_136
private def t_138 : TwoVarTree := .splitY3 t_90 t_137
private theorem c_138 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-131072) (917504) (131072) (131072) t_138 = true := combine_splitY3 (by decide) c_90 c_137
private def t_139 : TwoVarTree := .splitY2 t_87 t_138
private theorem c_139 : checkTwoVarTree true (851968) (458752) (65536) (65536) (-131072) (917504) (131072) (131072) t_139 = true := combine_splitY2 (by decide) c_87 c_138
private def t_140 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨116,-53⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨117,-51⟩ ⟨0,0⟩ 2))
private theorem c_140 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-131072) (851968) (131072) (65536) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitY3 (.leaf ⟨29,12⟩ ⟨84,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨3,2⟩ ⟨212,56⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,3⟩ ⟨144,-32⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_141 : checkTwoVarTree true (950272) (409600) (32768) (16384) (-196608) (983040) (65536) (65536) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.splitY3 (.leaf ⟨29,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,4⟩ ⟨200,24⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨9,10⟩ ⟨184,72⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_142 : checkTwoVarTree true (950272) (442368) (32768) (16384) (-196608) (983040) (65536) (65536) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitY2 t_141 t_142
private theorem c_143 : checkTwoVarTree true (950272) (425984) (32768) (32768) (-196608) (983040) (65536) (65536) t_143 = true := combine_splitY2 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .skip
private theorem c_144 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (-196608) (983040) (65536) (65536) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitX2 t_143 t_144
private theorem c_145 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-196608) (983040) (65536) (65536) t_145 = true := combine_splitX2 (by decide) c_143 c_144
private def t_146 : TwoVarTree := (.splitY3 (.leaf ⟨95,41⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,3⟩ ⟨120,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨7,3⟩ ⟨96,-14⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨7,3⟩ ⟨96,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,3⟩ ⟨88,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_146 : checkTwoVarTree true (950272) (409600) (32768) (16384) (-65536) (983040) (65536) (65536) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitY3 (.leaf ⟨58,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,3⟩ ⟨88,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,3⟩ ⟨72,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_147 : checkTwoVarTree true (950272) (442368) (32768) (16384) (-65536) (983040) (65536) (65536) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := .splitY2 t_146 t_147
private theorem c_148 : checkTwoVarTree true (950272) (425984) (32768) (32768) (-65536) (983040) (65536) (65536) t_148 = true := combine_splitY2 (by decide) c_146 c_147
private def t_149 : TwoVarTree := .skip
private theorem c_149 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (-65536) (983040) (65536) (65536) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitX2 t_148 t_149
private theorem c_150 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-65536) (983040) (65536) (65536) t_150 = true := combine_splitX2 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .splitX3 t_145 t_150
private theorem c_151 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-131072) (983040) (131072) (65536) t_151 = true := combine_splitX3 (by decide) c_145 c_150
private def t_152 : TwoVarTree := .splitY3 t_140 t_151
private theorem c_152 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-131072) (917504) (131072) (131072) t_152 = true := combine_splitY3 (by decide) c_140 c_151
private def t_153 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨110,-65⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨111,-64⟩ ⟨0,0⟩ 1))
private theorem c_153 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-131072) (851968) (131072) (65536) t_153 = true := by decide +kernel
private def t_154 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨14,5⟩ ⟨202,-26⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.leaf ⟨12,7⟩ ⟨184,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_154 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-196608) (983040) (65536) (65536) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨14,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.leaf ⟨12,7⟩ ⟨184,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))) .skip)
private theorem c_155 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-65536) (983040) (65536) (65536) t_155 = true := by decide +kernel
private def t_156 : TwoVarTree := .splitX3 t_154 t_155
private theorem c_156 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-131072) (983040) (131072) (65536) t_156 = true := combine_splitX3 (by decide) c_154 c_155
private def t_157 : TwoVarTree := .splitY3 t_153 t_156
private theorem c_157 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-131072) (917504) (131072) (131072) t_157 = true := combine_splitY3 (by decide) c_153 c_156
private def t_158 : TwoVarTree := .splitY2 t_152 t_157
private theorem c_158 : checkTwoVarTree true (983040) (458752) (65536) (65536) (-131072) (917504) (131072) (131072) t_158 = true := combine_splitY2 (by decide) c_152 c_157
private def t_159 : TwoVarTree := .splitX2 t_139 t_158
private theorem c_159 : checkTwoVarTree true (917504) (458752) (131072) (65536) (-131072) (917504) (131072) (131072) t_159 = true := combine_splitX2 (by decide) c_139 c_158
private def t_160 : TwoVarTree := .splitY2 t_46 t_159
private theorem c_160 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-131072) (917504) (131072) (131072) t_160 = true := combine_splitY2 (by decide) c_46 c_159

def s3_tree_165 : TwoVarTree := t_160
theorem s3_cert_165 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-131072) (917504) (131072) (131072) s3_tree_165 = true := c_160

end DualSmale
