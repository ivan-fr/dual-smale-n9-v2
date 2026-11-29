import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_0 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (425984) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,-12⟩ ⟨0,0⟩ ⟨-1,-143⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨11,-63⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨108,4⟩ ⟨0,0⟩ ⟨15,-127⟩ 5) (.leaf ⟨14,127⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,-127⟩ 4) (.leaf ⟨16,127⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_1 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (425984) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 3))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 3))) .skip))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 3) (.splitY3 (.leaf ⟨3,13⟩ ⟨0,0⟩ ⟨18,-1⟩ 3) (.leaf ⟨9,91⟩ ⟨0,0⟩ ⟨144,0⟩ 4))))
private theorem c_2 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (425984) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (425984) (835584) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (425984) (819200) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨62,4⟩ ⟨0,0⟩ ⟨19,-62⟩ 4) (.leaf ⟨12,63⟩ ⟨0,0⟩ ⟨64,0⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨64,2⟩ ⟨0,0⟩ ⟨15,-70⟩ 5) (.leaf ⟨23,126⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-124⟩ 6) (.leaf ⟨25,125⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_5 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (491520) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨112,2⟩ ⟨0,0⟩ ⟨31,-128⟩ 8) (.splitY3 (.leaf ⟨26,109⟩ ⟨0,0⟩ ⟨144,0⟩ 3) (.leaf ⟨19,88⟩ ⟨0,0⟩ ⟨136,-4⟩ 3)))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨15,89⟩ ⟨0,0⟩ ⟨142,-4⟩ 3))) .skip)))
private theorem c_6 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (491520) (802816) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,-31⟩ 4) (.splitY3 (.leaf ⟨19,70⟩ ⟨0,1⟩ ⟨152,8⟩ 3) (.leaf ⟨15,97⟩ ⟨0,0⟩ ⟨152,0⟩ 4)))
private theorem c_7 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (491520) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (491520) (802816) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (491520) (802816) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨17,88⟩ ⟨0,0⟩ ⟨128,-4⟩ 3) (.leaf ⟨22,91⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨7,74⟩ ⟨0,0⟩ ⟨120,2⟩ 7) (.leaf ⟨-1,59⟩ ⟨0,1⟩ ⟨194,24⟩ 4)))
private theorem c_10 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (491520) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,90⟩ ⟨0,0⟩ ⟨128,6⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-14,-127⟩ 3)) (.splitY3 (.leaf ⟨11,90⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨12,61⟩ ⟨0,1⟩ ⟨194,12⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))))
private theorem c_11 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (491520) (835584) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (491520) (835584) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨9,94⟩ ⟨0,0⟩ ⟨148,8⟩ 3)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨128,0⟩ 6))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,7⟩ ⟨1,0⟩ ⟨140,0⟩ 6)) (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨1,0⟩ ⟨138,2⟩ 5)))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨7,13⟩ ⟨1,0⟩ ⟨144,-4⟩ 8)) (.splitX2 .skip (.leaf ⟨6,45⟩ ⟨0,1⟩ ⟨146,16⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨148,4⟩ 4)))))
private theorem c_13 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (491520) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-1,15⟩ ⟨0,0⟩ ⟨24,6⟩ 6) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨2,9⟩ ⟨1,0⟩ ⟨150,12⟩ 4) (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨162,16⟩ 4)))) (.splitY3 (.splitY2 (.leaf ⟨11,76⟩ ⟨0,0⟩ ⟨132,-16⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 8)))
private theorem c_14 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (491520) (835584) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (491520) (835584) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (491520) (835584) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitY3 t_9 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (491520) (819200) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitX3 t_4 t_17
private theorem c_18 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (458752) (819200) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_4 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨13,92⟩ ⟨0,0⟩ ⟨142,-8⟩ 4) (.leaf ⟨11,66⟩ ⟨0,0⟩ ⟨116,-16⟩ 5)) (.splitY3 (.leaf ⟨1,20⟩ ⟨0,0⟩ ⟨33,0⟩ 5) (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨144,0⟩ 7)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨144,4⟩ 4)))))
private theorem c_19 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (425984) (868352) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨5,92⟩ ⟨0,0⟩ ⟨136,8⟩ 4) (.leaf ⟨4,35⟩ ⟨0,0⟩ ⟨60,-6⟩ 6)) (.splitY3 (.leaf ⟨3,54⟩ ⟨0,0⟩ ⟨88,0⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5))))
private theorem c_20 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (425984) (868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (425984) (868352) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨19,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨134,0⟩ 4))) (.leaf ⟨-5,63⟩ ⟨0,0⟩ ⟨120,6⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨3,45⟩ ⟨0,1⟩ ⟨124,8⟩ 4) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨128,16⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨144,8⟩ 4)) (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨140,6⟩ 5))))
private theorem c_22 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (425984) (868352) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨5,76⟩ ⟨0,0⟩ ⟨130,0⟩ 4) (.splitY2 (.leaf ⟨12,63⟩ ⟨0,0⟩ ⟨118,-24⟩ 4) (.leaf ⟨-4,63⟩ ⟨0,0⟩ ⟨128,10⟩ 5))) (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-12,-63⟩ 5) (.leaf ⟨2,31⟩ ⟨0,0⟩ ⟨60,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨4,8⟩ ⟨1,0⟩ ⟨168,-4⟩ 3) (.leaf ⟨6,13⟩ ⟨1,0⟩ ⟨184,2⟩ 3)) (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨160,24⟩ 4))))
private theorem c_23 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (425984) (868352) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (425984) (868352) (32768) (16384) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (425984) (868352) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨-7,63⟩ ⟨0,0⟩ ⟨120,4⟩ 6) (.leaf ⟨-5,64⟩ ⟨0,0⟩ ⟨128,-2⟩ 7)) (.leaf ⟨1,7⟩ ⟨1,0⟩ ⟨176,-16⟩ 7)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨152,0⟩ 5)) (.splitY2 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨148,16⟩ 6) (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨154,16⟩ 4))))
private theorem c_26 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (425984) (901120) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨0,16⟩ ⟨1,0⟩ ⟨180,30⟩ 5)) (.leaf ⟨5,39⟩ ⟨1,1⟩ ⟨218,4⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7)))
private theorem c_27 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (425984) (901120) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (425984) (901120) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨9,64⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨3,7⟩ ⟨1,-1⟩ ⟨152,-46⟩ 5)) (.splitY2 (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨170,-12⟩ 3) (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨1,-1⟩ ⟨124,0⟩ 4)))) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨144,16⟩ 5) (.splitX2 .skip (.leaf ⟨-1,8⟩ ⟨1,0⟩ ⟨160,24⟩ 3))) (.splitY2 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨160,16⟩ 4) (.splitX2 .skip (.leafQ3 5)))))
private theorem c_29 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (425984) (901120) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨180,4⟩ 7) (.splitY2 (.leaf ⟨5,24⟩ ⟨1,1⟩ ⟨218,38⟩ 3) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨156,0⟩ 4))))
private theorem c_30 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (409600) (901120) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.leaf ⟨0,3⟩ ⟨1,0⟩ ⟨162,36⟩ 5) (.splitX2 (.leaf ⟨-1,8⟩ ⟨1,0⟩ ⟨168,32⟩ 3) (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨184,32⟩ 3)))
private theorem c_31 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (442368) (892928) (16384) (8192) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨138,0⟩ 3) (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨126,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨160,0⟩ 3) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨156,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨168,0⟩ 6)))
private theorem c_32 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (442368) (909312) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (442368) (901120) (16384) (16384) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (425984) (901120) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (425984) (901120) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitY2 t_28 t_35
private theorem c_36 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (425984) (901120) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_28 c_35
private def t_37 : TwoVarTree := .splitY3 t_25 t_36
private theorem c_37 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (425984) (884736) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_25 c_36
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)))
private theorem c_38 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (475136) (868352) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_39 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (507904) (868352) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (491520) (868352) (32768) (16384) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 8) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)))
private theorem c_41 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (491520) (868352) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (491520) (868352) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨1,0⟩ ⟨154,0⟩ 5)) (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨1,0⟩ ⟨154,8⟩ 5))) (.splitY2 (.splitX2 .skip (.leaf ⟨2,8⟩ ⟨1,0⟩ ⟨162,20⟩ 4)) (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨1,0⟩ ⟨160,18⟩ 4)))) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨2,5⟩ ⟨1,0⟩ ⟨140,16⟩ 8)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨2,3⟩ ⟨1,0⟩ ⟨154,16⟩ 5))))
private theorem c_43 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (491520) (868352) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨0,16⟩ ⟨1,0⟩ ⟨168,32⟩ 4) (.leaf ⟨6,13⟩ ⟨1,0⟩ ⟨188,12⟩ 4))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨6,13⟩ ⟨1,0⟩ ⟨204,8⟩ 8)))
private theorem c_44 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (491520) (868352) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (491520) (868352) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (491520) (868352) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 8) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨170,32⟩ 7)))
private theorem c_47 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (491520) (901120) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨5,11⟩ ⟨1,0⟩ ⟨212,12⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))
private theorem c_48 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (491520) (901120) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (491520) (901120) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨160,16⟩ 6) (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨160,16⟩ 4)) (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨160,32⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨4,8⟩ ⟨1,0⟩ ⟨172,16⟩ 4) (.leaf ⟨2,3⟩ ⟨1,0⟩ ⟨156,32⟩ 4)) (.leaf ⟨3,5⟩ ⟨1,0⟩ ⟨214,14⟩ 3)))
private theorem c_50 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (491520) (901120) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨184,32⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨144,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨142,0⟩ 3)))) (.splitY2 (.splitX2 (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨184,48⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨140,0⟩ 3) .skip)) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨128,0⟩ 8) (.leaf ⟨2,4⟩ ⟨1,-1⟩ ⟨164,0⟩ 5))))
private theorem c_51 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (475136) (901120) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨6,11⟩ ⟨1,0⟩ ⟨216,16⟩ 4) (.splitX2 (.leafQ3 8) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨150,0⟩ 3) (.leaf ⟨3,7⟩ ⟨1,0⟩ ⟨218,42⟩ 2)))) (.leaf ⟨1,3⟩ ⟨1,0⟩ ⟨218,66⟩ 4))
private theorem c_52 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (507904) (901120) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (491520) (901120) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (491520) (901120) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY2 t_49 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (491520) (901120) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY3 t_46 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (491520) (884736) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_46 c_55
private def t_57 : TwoVarTree := .splitX3 t_37 t_56
private theorem c_57 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (458752) (884736) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_37 c_56
private def t_58 : TwoVarTree := .splitY3 t_18 t_57
private theorem c_58 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (458752) (851968) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_18 c_57
private def t_59 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_59 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (425984) (802816) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,-127⟩ 5) (.leaf ⟨19,127⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,-127⟩ 6) .skip))
private theorem c_60 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (425984) (835584) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,-127⟩ 3) (.splitY3 (.leaf ⟨22,105⟩ ⟨0,0⟩ ⟨144,-4⟩ 3) (.leaf ⟨11,78⟩ ⟨0,0⟩ ⟨122,-8⟩ 4))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,-63⟩ 4) (.splitY3 (.leaf ⟨20,107⟩ ⟨0,0⟩ ⟨146,0⟩ 3) (.leaf ⟨1,92⟩ ⟨0,0⟩ ⟨140,6⟩ 4))))
private theorem c_61 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (425984) (835584) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (425984) (835584) (32768) (16384) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY3 t_59 t_62
private theorem c_63 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (425984) (819200) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨5,128⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨28,125⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX3 (.leaf ⟨1,16⟩ ⟨0,0⟩ ⟨16,0⟩ 6) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 4) (.splitY3 (.leaf ⟨14,59⟩ ⟨0,0⟩ ⟨80,-2⟩ 3) (.leaf ⟨15,89⟩ ⟨0,0⟩ ⟨136,-10⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,-123⟩ 4) (.splitY3 (.leaf ⟨11,57⟩ ⟨0,0⟩ ⟨76,0⟩ 3) .skip))))
private theorem c_64 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (491520) (802816) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨11,90⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨25,92⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨13,91⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) .skip)))) .skip)
private theorem c_65 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (491520) (835584) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.leaf ⟨13,80⟩ ⟨0,0⟩ ⟨132,0⟩ 6) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-11,-128⟩ 4) (.splitX2 (.leaf ⟨2,12⟩ ⟨1,0⟩ ⟨164,36⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,-64⟩ 4))))
private theorem c_66 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (475136) (835584) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨-3,76⟩ ⟨0,0⟩ ⟨130,10⟩ 6) (.splitX2 (.leaf ⟨8,19⟩ ⟨1,0⟩ ⟨184,16⟩ 4) (.leaf ⟨9,23⟩ ⟨1,0⟩ ⟨200,26⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨6,18⟩ ⟨1,0⟩ ⟨188,28⟩ 5) .skip) (.splitX2 (.leaf ⟨3,16⟩ ⟨1,0⟩ ⟨184,36⟩ 4) .skip)))
private theorem c_67 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (507904) (835584) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (491520) (835584) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .skip
private theorem c_69 : checkTwoVarTree true (-819200) (360448) (32768) (32768) (491520) (835584) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (491520) (835584) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_65 t_70
private theorem c_71 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (491520) (835584) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_65 c_70
private def t_72 : TwoVarTree := .splitY3 t_64 t_71
private theorem c_72 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (491520) (819200) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_64 c_71
private def t_73 : TwoVarTree := .splitX3 t_63 t_72
private theorem c_73 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (458752) (819200) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_63 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,46⟩ ⟨0,0⟩ ⟨68,0⟩ 4) (.leaf ⟨-12,95⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨8,81⟩ ⟨0,0⟩ ⟨132,0⟩ 8) (.splitY2 .skip (.splitX2 (.leaf ⟨2,9⟩ ⟨1,0⟩ ⟨184,32⟩ 5) .skip)))) .skip)
private theorem c_74 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (425984) (868352) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,47⟩ ⟨0,0⟩ ⟨80,6⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨12,63⟩ ⟨0,0⟩ ⟨116,-24⟩ 4) (.leaf ⟨13,67⟩ ⟨0,0⟩ ⟨132,-16⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)))) (.splitY3 (.leaf ⟨5,54⟩ ⟨1,1⟩ ⟨218,24⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨3,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.leaf ⟨3,64⟩ ⟨0,0⟩ ⟨128,0⟩ 6))))
private theorem c_75 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (425984) (868352) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨-15,47⟩ ⟨0,0⟩ ⟨78,28⟩ 5) .skip) .skip)
private theorem c_76 : checkTwoVarTree true (-819200) (360448) (32768) (32768) (425984) (868352) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (425984) (868352) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY2 t_74 t_77
private theorem c_78 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (425984) (868352) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨-7,64⟩ ⟨0,0⟩ ⟨128,6⟩ 5) .skip)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6) .skip) (.leaf ⟨3,13⟩ ⟨1,0⟩ ⟨206,20⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7))) (.splitY3 (.leaf ⟨1,11⟩ ⟨1,0⟩ ⟨196,56⟩ 7) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6))) .skip))
private theorem c_79 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (425984) (901120) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (425984) (884736) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨2,12⟩ ⟨1,0⟩ ⟨172,36⟩ 7) .skip)) .skip) .skip) .skip)
private theorem c_81 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (491520) (868352) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨2,14⟩ ⟨1,0⟩ ⟨190,32⟩ 4) .skip) (.splitX2 (.leaf ⟨14,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨15,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨130,0⟩ 5) .skip) .skip) (.leaf ⟨7,15⟩ ⟨1,0⟩ ⟨218,22⟩ 4))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨2,14⟩ ⟨1,0⟩ ⟨184,48⟩ 5) .skip) (.splitX2 (.leaf ⟨2,15⟩ ⟨1,0⟩ ⟨190,48⟩ 4) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨162,0⟩ 4) .skip) .skip)))) .skip)
private theorem c_82 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (491520) (868352) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (491520) (868352) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7)) .skip) .skip) .skip))
private theorem c_84 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (491520) (901120) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (491520) (884736) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_80 t_85
private theorem c_86 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (458752) (884736) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_80 c_85
private def t_87 : TwoVarTree := .splitY3 t_73 t_86
private theorem c_87 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (458752) (851968) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_73 c_86
private def t_88 : TwoVarTree := .splitX2 t_58 t_87
private theorem c_88 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (458752) (851968) (65536) (65536) t_88 = true := combine_splitX2 (by decide) c_58 c_87

def s3_tree_32 : TwoVarTree := t_88
theorem s3_cert_32 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (458752) (851968) (65536) (65536) s3_tree_32 = true := c_88

end DualSmale
