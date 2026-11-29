import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨148,-12⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨160,-8⟩ ⟨0,0⟩ 4)))))
private theorem c_0 : checkTwoVarTree true (409600) (802816) (16384) (16384) (32768) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨4,11⟩ ⟨108,0⟩ ⟨0,0⟩ 6) (.leaf ⟨4,11⟩ ⟨130,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨140,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨160,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨4,11⟩ ⟨200,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨172,0⟩ ⟨0,0⟩ 6) (.leaf ⟨4,11⟩ ⟨212,16⟩ ⟨0,0⟩ 3))))
private theorem c_1 : checkTwoVarTree true (442368) (802816) (16384) (16384) (32768) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (425984) (802816) (32768) (16384) (32768) (933888) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (425984) (802816) (32768) (16384) (32768) (966656) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (425984) (802816) (32768) (16384) (32768) (950272) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨160,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨212,-12⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨180,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨2,4⟩ ⟨91,-8⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨44,-10⟩ ⟨0,0⟩ 4) (.leaf ⟨1,4⟩ ⟨104,8⟩ ⟨3,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨104,52⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨112,56⟩ ⟨0,0⟩ 3))))))
private theorem c_5 : checkTwoVarTree true (409600) (835584) (16384) (16384) (32768) (950272) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨64,1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,5⟩ ⟨128,72⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨35,9⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨77,18⟩ ⟨0,0⟩ 3)))))
private theorem c_6 : checkTwoVarTree true (442368) (827392) (16384) (8192) (32768) (950272) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨2,7⟩ ⟨212,44⟩ ⟨6,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,6⟩ ⟨118,56⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨70,6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,6⟩ ⟨124,72⟩ ⟨0,0⟩ 4) (.leaf ⟨1,5⟩ ⟨176,84⟩ ⟨0,0⟩ 3))))
private theorem c_7 : checkTwoVarTree true (442368) (843776) (16384) (8192) (32768) (950272) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (442368) (835584) (16384) (16384) (32768) (950272) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (425984) (835584) (32768) (16384) (32768) (950272) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitY2 t_4 t_9
private theorem c_10 : checkTwoVarTree true (425984) (819200) (32768) (32768) (32768) (950272) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_4 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨176,-8⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨172,16⟩ ⟨0,0⟩ 5))))) (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨146,0⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨150,0⟩ ⟨0,0⟩ 4)))) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨212,24⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨4,9⟩ ⟨200,24⟩ ⟨0,0⟩ 4)))))
private theorem c_11 : checkTwoVarTree true (425984) (802816) (32768) (16384) (98304) (933888) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨192,-8⟩ ⟨0,0⟩ 7) (.leaf ⟨1,4⟩ ⟨78,18⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨4,11⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,4⟩ ⟨78,18⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,3⟩ ⟨76,15⟩ ⟨0,0⟩ 4)))
private theorem c_12 : checkTwoVarTree true (409600) (827392) (16384) (8192) (98304) (933888) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨64,1⟩ ⟨0,0⟩ 3) (.leaf ⟨2,5⟩ ⟨144,8⟩ ⟨7,-3⟩ 3)) (.splitX2 (.leaf ⟨4,13⟩ ⟨218,8⟩ ⟨22,-7⟩ 4) (.leaf ⟨4,8⟩ ⟨184,12⟩ ⟨16,-5⟩ 3)))
private theorem c_13 : checkTwoVarTree true (409600) (843776) (16384) (8192) (98304) (933888) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (409600) (835584) (16384) (16384) (98304) (933888) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨5,8⟩ ⟨200,-8⟩ ⟨4,-2⟩ 3) (.leaf ⟨2,7⟩ ⟨138,32⟩ ⟨6,-1⟩ 3)) (.splitX2 (.leaf ⟨2,7⟩ ⟨130,30⟩ ⟨6,-1⟩ 3) (.leaf ⟨3,6⟩ ⟨128,0⟩ ⟨7,-3⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-5⟩ 5)))
private theorem c_15 : checkTwoVarTree true (442368) (835584) (16384) (16384) (98304) (933888) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (425984) (835584) (32768) (16384) (98304) (933888) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (425984) (819200) (32768) (32768) (98304) (933888) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨84,21⟩ ⟨0,0⟩ 3))) .skip)) (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨82,17⟩ ⟨0,0⟩ 3))) .skip) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨55,4⟩ ⟨0,0⟩ 6) (.leaf ⟨1,7⟩ ⟨138,46⟩ ⟨5,-1⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨64,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,8⟩ ⟨204,36⟩ ⟨6,-1⟩ 4))))))
private theorem c_18 : checkTwoVarTree true (425984) (819200) (32768) (32768) (98304) (966656) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (425984) (819200) (32768) (32768) (98304) (950272) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_10 t_19
private theorem c_20 : checkTwoVarTree true (425984) (819200) (32768) (32768) (65536) (950272) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_10 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨148,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨200,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,11⟩ ⟨160,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨200,16⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,5⟩ ⟨176,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨0,7⟩ ⟨112,64⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨198,-8⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨70,17⟩ ⟨0,0⟩ 3))))))
private theorem c_21 : checkTwoVarTree true (475136) (802816) (16384) (16384) (32768) (950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨152,56⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨5,11⟩ ⟨200,8⟩ ⟨0,0⟩ 6)) (.splitX2 .skip (.leaf ⟨5,11⟩ ⟨212,16⟩ ⟨0,0⟩ 7)))) (.splitY3 (.leaf ⟨7,5⟩ ⟨200,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,4⟩ ⟨78,18⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨176,-64⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,7⟩ ⟨188,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨5,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 3)))))
private theorem c_22 : checkTwoVarTree true (507904) (802816) (16384) (16384) (32768) (950272) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (491520) (802816) (32768) (16384) (32768) (950272) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨168,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,9⟩ ⟨192,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨184,16⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,7⟩ ⟨112,72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,7⟩ ⟨112,64⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,4⟩ ⟨81,6⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨41,4⟩ ⟨0,0⟩ 4))))))
private theorem c_24 : checkTwoVarTree true (475136) (802816) (16384) (16384) (98304) (950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,5⟩ ⟨100,-10⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,7⟩ ⟨156,-28⟩ ⟨0,0⟩ 3))))) (.splitY3 (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨5,3⟩ ⟨140,-52⟩ ⟨0,0⟩ 4) (.leaf ⟨7,5⟩ ⟨200,-68⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨32,-1⟩ ⟨0,0⟩ 6) (.leaf ⟨1,12⟩ ⟨208,84⟩ ⟨10,-2⟩ 4)))))
private theorem c_25 : checkTwoVarTree true (507904) (802816) (16384) (16384) (98304) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (491520) (802816) (32768) (16384) (98304) (950272) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (491520) (802816) (32768) (16384) (65536) (950272) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitY3 (.leaf ⟨4,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,4⟩ ⟨77,18⟩ ⟨0,0⟩ 4) (.leaf ⟨5,4⟩ ⟨168,-48⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,4⟩ ⟨84,18⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨64,1⟩ ⟨0,0⟩ 3))))
private theorem c_28 : checkTwoVarTree true (475136) (827392) (16384) (8192) (32768) (950272) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨2,5⟩ ⟨204,40⟩ ⟨2,-1⟩ 2) (.splitX3 (.leaf ⟨4,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,3⟩ ⟨184,70⟩ ⟨6,-1⟩ 2))))
private theorem c_29 : checkTwoVarTree true (475136) (843776) (16384) (8192) (32768) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (475136) (835584) (16384) (16384) (32768) (950272) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨5,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 3))
private theorem c_31 : checkTwoVarTree true (507904) (835584) (16384) (16384) (32768) (950272) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (491520) (835584) (32768) (16384) (32768) (950272) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨4,9⟩ ⟨204,40⟩ ⟨6,-2⟩ 2) (.leaf ⟨3,6⟩ ⟨120,0⟩ ⟨7,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨55,3⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,8⟩ ⟨176,68⟩ ⟨0,0⟩ 3) (.leaf ⟨3,9⟩ ⟨204,44⟩ ⟨6,-1⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨64,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-60⟩ ⟨1,-2⟩ 5))))
private theorem c_33 : checkTwoVarTree true (475136) (827392) (16384) (8192) (98304) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,6⟩ ⟨150,42⟩ ⟨7,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨2,4⟩ ⟨148,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨7,-3⟩ 3))))
private theorem c_34 : checkTwoVarTree true (475136) (843776) (16384) (8192) (98304) (950272) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (475136) (835584) (16384) (16384) (98304) (950272) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨184,-12⟩ ⟨8,-5⟩ 3) (.splitX3 (.leaf ⟨3,11⟩ ⟨214,58⟩ ⟨10,-3⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-60⟩ ⟨5,-4⟩ 4) (.leaf ⟨6,9⟩ ⟨200,0⟩ ⟨14,-7⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3))))
private theorem c_36 : checkTwoVarTree true (507904) (835584) (16384) (16384) (98304) (950272) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (491520) (835584) (32768) (16384) (98304) (950272) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_32 t_37
private theorem c_38 : checkTwoVarTree true (491520) (835584) (32768) (16384) (65536) (950272) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_32 c_37
private def t_39 : TwoVarTree := .splitY2 t_27 t_38
private theorem c_39 : checkTwoVarTree true (491520) (819200) (32768) (32768) (65536) (950272) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_27 c_38
private def t_40 : TwoVarTree := .splitX2 t_20 t_39
private theorem c_40 : checkTwoVarTree true (458752) (819200) (65536) (32768) (65536) (950272) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_20 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,8⟩ ⟨170,80⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨70,6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,2⟩ ⟨57,3⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,3⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨148,40⟩ ⟨5,-1⟩ 4) (.leaf ⟨0,2⟩ ⟨148,32⟩ ⟨7,-1⟩ 5))))
private theorem c_41 : checkTwoVarTree true (409600) (868352) (16384) (16384) (32768) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,36⟩ ⟨8,-3⟩ 3) (.splitX3 (.leaf ⟨2,4⟩ ⟨208,-8⟩ ⟨1,-1⟩ 3) (.leaf ⟨2,6⟩ ⟨152,48⟩ ⟨7,-1⟩ 6))) (.leaf ⟨0,0⟩ ⟨140,72⟩ ⟨3,1⟩ 8))
private theorem c_42 : checkTwoVarTree true (442368) (868352) (16384) (16384) (32768) (950272) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (425984) (868352) (32768) (16384) (32768) (950272) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨12,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨3,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨66,3⟩ ⟨0,0⟩ 4) (.leaf ⟨2,8⟩ ⟨204,16⟩ ⟨7,-3⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨64,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,6⟩ ⟨138,12⟩ ⟨9,-3⟩ 5))))
private theorem c_44 : checkTwoVarTree true (409600) (860160) (16384) (8192) (98304) (950272) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-4⟩ ⟨11,-5⟩ 3) (.splitX3 (.leaf ⟨2,4⟩ ⟨200,16⟩ ⟨14,-5⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨3,-1⟩ 3))))
private theorem c_45 : checkTwoVarTree true (409600) (876544) (16384) (8192) (98304) (950272) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (409600) (868352) (16384) (16384) (98304) (950272) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-3⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨142,18⟩ ⟨5,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,8⟩ ⟨208,20⟩ ⟨16,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨14,-5⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))))
private theorem c_47 : checkTwoVarTree true (442368) (868352) (16384) (16384) (98304) (950272) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (425984) (868352) (32768) (16384) (98304) (950272) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_43 t_48
private theorem c_49 : checkTwoVarTree true (425984) (868352) (32768) (16384) (65536) (950272) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_43 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 5))
private theorem c_50 : checkTwoVarTree true (425984) (901120) (32768) (16384) (32768) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-5⟩ 3))) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 4))
private theorem c_51 : checkTwoVarTree true (425984) (901120) (32768) (16384) (98304) (950272) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (425984) (901120) (32768) (16384) (65536) (950272) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (425984) (884736) (32768) (32768) (65536) (950272) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨192,68⟩ ⟨4,-1⟩ 6) (.leaf ⟨2,4⟩ ⟨212,36⟩ ⟨2,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,60⟩ ⟨4,-1⟩ 3))
private theorem c_54 : checkTwoVarTree true (491520) (868352) (32768) (16384) (32768) (950272) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3))) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨7,-3⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨5,-3⟩ 2)))
private theorem c_55 : checkTwoVarTree true (491520) (868352) (32768) (16384) (98304) (950272) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (491520) (868352) (32768) (16384) (65536) (950272) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨6,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 2)))
private theorem c_57 : checkTwoVarTree true (491520) (901120) (32768) (16384) (65536) (950272) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (491520) (884736) (32768) (32768) (65536) (950272) (65536) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_53 t_58
private theorem c_59 : checkTwoVarTree true (458752) (884736) (65536) (32768) (65536) (950272) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_53 c_58
private def t_60 : TwoVarTree := .splitY2 t_40 t_59
private theorem c_60 : checkTwoVarTree true (458752) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_60 = true := combine_splitY2 (by decide) c_40 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (425984) (819200) (32768) (32768) (32768) (1015808) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree true (491520) (802816) (32768) (16384) (32768) (999424) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨56,3⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨68,5⟩ ⟨0,0⟩ 3)))))
private theorem c_63 : checkTwoVarTree true (475136) (835584) (16384) (16384) (32768) (999424) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,7⟩ ⟨142,78⟩ ⟨0,0⟩ 5)) (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨63,-2⟩ ⟨0,0⟩ 5))) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨68,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨70,2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,6⟩ ⟨212,12⟩ ⟨2,-1⟩ 3))))
private theorem c_64 : checkTwoVarTree true (507904) (835584) (16384) (16384) (32768) (999424) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (491520) (835584) (32768) (16384) (32768) (999424) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_62 t_65
private theorem c_66 : checkTwoVarTree true (491520) (819200) (32768) (32768) (32768) (999424) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (491520) (819200) (32768) (32768) (32768) (1032192) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (491520) (819200) (32768) (32768) (32768) (1015808) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_61 t_68
private theorem c_69 : checkTwoVarTree true (458752) (819200) (65536) (32768) (32768) (1015808) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_61 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨73,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))))) .skip)
private theorem c_70 : checkTwoVarTree true (425984) (868352) (32768) (16384) (32768) (1015808) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨2,8⟩ ⟨218,-8⟩ ⟨13,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 4)) .skip))
private theorem c_71 : checkTwoVarTree true (409600) (901120) (16384) (16384) (32768) (1015808) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-52⟩ ⟨5,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨136,20⟩ ⟨7,-3⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨212,-28⟩ ⟨5,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨5,-4⟩ 3)))))
private theorem c_72 : checkTwoVarTree true (442368) (901120) (16384) (16384) (32768) (1015808) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (425984) (901120) (32768) (16384) (32768) (1015808) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitY2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (425984) (884736) (32768) (32768) (32768) (1015808) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨2,6⟩ ⟨200,36⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,2⟩ ⟨204,-12⟩ ⟨2,-1⟩ 3) (.leaf ⟨2,6⟩ ⟨218,50⟩ ⟨12,-3⟩ 5)) .skip))
private theorem c_75 : checkTwoVarTree true (475136) (868352) (16384) (16384) (32768) (1015808) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨4,6⟩ ⟨212,12⟩ ⟨8,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨6,-5⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-36⟩ ⟨6,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,8⟩ ⟨216,32⟩ ⟨8,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨6,-5⟩ 3)))))
private theorem c_76 : checkTwoVarTree true (507904) (868352) (16384) (16384) (32768) (1015808) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (491520) (868352) (32768) (16384) (32768) (1015808) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-36⟩ ⟨7,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,6⟩ ⟨212,-2⟩ ⟨6,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-52⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-52⟩ ⟨5,-4⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-32⟩ ⟨8,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-56⟩ ⟨9,-8⟩ 4))))
private theorem c_78 : checkTwoVarTree true (475136) (901120) (16384) (16384) (32768) (1015808) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨192,-32⟩ ⟨6,-5⟩ 8)) (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨6,-5⟩ 4))
private theorem c_79 : checkTwoVarTree true (507904) (901120) (16384) (16384) (32768) (1015808) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (491520) (901120) (32768) (16384) (32768) (1015808) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY2 t_77 t_80
private theorem c_81 : checkTwoVarTree true (491520) (884736) (32768) (32768) (32768) (1015808) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_77 c_80
private def t_82 : TwoVarTree := .splitX2 t_74 t_81
private theorem c_82 : checkTwoVarTree true (458752) (884736) (65536) (32768) (32768) (1015808) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_74 c_81
private def t_83 : TwoVarTree := .splitY2 t_69 t_82
private theorem c_83 : checkTwoVarTree true (458752) (851968) (65536) (65536) (32768) (1015808) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_69 c_82
private def t_84 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,12⟩ ⟨218,16⟩ ⟨8,-5⟩ 4))) (.splitX2 (.leaf ⟨2,3⟩ ⟨106,4⟩ ⟨2,-2⟩ 5) (.leaf ⟨4,8⟩ ⟨200,0⟩ ⟨8,-5⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨212,-44⟩ ⟨3,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,-52⟩ ⟨5,-4⟩ 4)))))) .skip))
private theorem c_84 : checkTwoVarTree true (458752) (819200) (65536) (32768) (98304) (1015808) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨2,8⟩ ⟨212,24⟩ ⟨9,-4⟩ 6) (.leaf ⟨2,4⟩ ⟨148,24⟩ ⟨7,-3⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨2,4⟩ ⟨204,40⟩ ⟨8,-1⟩ 3)) (.leaf ⟨2,6⟩ ⟨212,40⟩ ⟨14,-3⟩ 4))))) .skip)
private theorem c_85 : checkTwoVarTree true (425984) (868352) (32768) (16384) (98304) (1015808) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨204,20⟩ ⟨6,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-8⟩ ⟨4,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨212,16⟩ ⟨14,-5⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 4)) .skip))
private theorem c_86 : checkTwoVarTree true (409600) (901120) (16384) (16384) (98304) (1015808) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-5⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨212,32⟩ ⟨12,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨14,-5⟩ 3)))))
private theorem c_87 : checkTwoVarTree true (442368) (901120) (16384) (16384) (98304) (1015808) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (425984) (901120) (32768) (16384) (98304) (1015808) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (425984) (884736) (32768) (32768) (98304) (1015808) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨140,46⟩ ⟨3,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitY2 .skip (.leaf ⟨2,4⟩ ⟨136,18⟩ ⟨7,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨154,16⟩ ⟨7,-3⟩ 6))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3))) .skip))
private theorem c_90 : checkTwoVarTree true (475136) (868352) (16384) (16384) (98304) (1015808) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,8⟩ ⟨210,26⟩ ⟨14,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨7,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 3))) .skip)
private theorem c_91 : checkTwoVarTree true (507904) (860160) (16384) (8192) (98304) (1015808) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,38⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨48,-19⟩ ⟨2,-2⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3))))
private theorem c_92 : checkTwoVarTree true (507904) (876544) (16384) (8192) (98304) (1015808) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (507904) (868352) (16384) (16384) (98304) (1015808) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX2 t_90 t_93
private theorem c_94 : checkTwoVarTree true (491520) (868352) (32768) (16384) (98304) (1015808) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨7,-3⟩ 3)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨7,-3⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨14,-5⟩ 4))))
private theorem c_95 : checkTwoVarTree true (475136) (901120) (16384) (16384) (98304) (1015808) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨7,-3⟩ 6))) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 4))
private theorem c_96 : checkTwoVarTree true (507904) (901120) (16384) (16384) (98304) (1015808) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (491520) (901120) (32768) (16384) (98304) (1015808) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitY2 t_94 t_97
private theorem c_98 : checkTwoVarTree true (491520) (884736) (32768) (32768) (98304) (1015808) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_94 c_97
private def t_99 : TwoVarTree := .splitX2 t_89 t_98
private theorem c_99 : checkTwoVarTree true (458752) (884736) (65536) (32768) (98304) (1015808) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_89 c_98
private def t_100 : TwoVarTree := .splitY2 t_84 t_99
private theorem c_100 : checkTwoVarTree true (458752) (851968) (65536) (65536) (98304) (1015808) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_84 c_99
private def t_101 : TwoVarTree := .splitX3 t_83 t_100
private theorem c_101 : checkTwoVarTree true (458752) (851968) (65536) (65536) (65536) (1015808) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_83 c_100
private def t_102 : TwoVarTree := .splitY3 t_60 t_101
private theorem c_102 : checkTwoVarTree true (458752) (851968) (65536) (65536) (65536) (983040) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_60 c_101

def s3_tree_337 : TwoVarTree := t_102
theorem s3_cert_337 : checkTwoVarTree true (458752) (851968) (65536) (65536) (65536) (983040) (65536) (65536) s3_tree_337 = true := c_102

end DualSmale
