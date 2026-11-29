import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨4,11⟩ ⟨126,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨4,11⟩ ⟨140,-4⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_0 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-98304) (933888) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨6,12⟩ ⟨182,-16⟩ ⟨1,-8⟩ 2) .skip))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨4,11⟩ ⟨122,-8⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_1 : checkTwoVarTree true (442368) (794624) (16384) (8192) (-98304) (933888) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,11⟩ ⟨106,-8⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨5,12⟩ ⟨152,-16⟩ ⟨1,-7⟩ 4) (.leaf ⟨4,11⟩ ⟨126,-6⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨3,11⟩ ⟨94,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨3,11⟩ ⟨120,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,11⟩ ⟨128,-8⟩ ⟨0,0⟩ 4)))
private theorem c_2 : checkTwoVarTree true (442368) (811008) (16384) (8192) (-98304) (933888) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-98304) (933888) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-98304) (933888) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨4,11⟩ ⟨126,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨3,11⟩ ⟨118,2⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨136,-16⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨4,11⟩ ⟨140,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,11⟩ ⟨140,-16⟩ ⟨0,0⟩ 4)))
private theorem c_5 : checkTwoVarTree true (409600) (827392) (16384) (8192) (-98304) (933888) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-3,12⟩ ⟨148,68⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨16,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨35,8⟩ ⟨0,0⟩ 7))
private theorem c_6 : checkTwoVarTree true (409600) (843776) (16384) (8192) (-98304) (933888) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-98304) (933888) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨148,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨1,3⟩ ⟨52,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨66,6⟩ ⟨0,0⟩ 4))
private theorem c_8 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-98304) (933888) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-98304) (933888) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_4 t_9
private theorem c_10 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-98304) (933888) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_4 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨80,48⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨78,32⟩ ⟨0,0⟩ 6)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨144,-16⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,6⟩ ⟨92,48⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨36,9⟩ ⟨0,0⟩ 4))))))
private theorem c_11 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-98304) (966656) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-98304) (950272) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨118,-4⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨136,8⟩ ⟨0,0⟩ 4)))))
private theorem c_13 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-32768) (933888) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨108,-4⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 (.leaf ⟨4,11⟩ ⟨96,-10⟩ ⟨0,0⟩ 6) (.leaf ⟨4,11⟩ ⟨120,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,11⟩ ⟨108,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨140,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,11⟩ ⟨150,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨144,0⟩ ⟨0,0⟩ 5) (.leaf ⟨4,11⟩ ⟨176,0⟩ ⟨0,0⟩ 3))))
private theorem c_14 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-32768) (933888) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-32768) (933888) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨4,11⟩ ⟨160,-24⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨152,-12⟩ ⟨0,0⟩ 5) (.leaf ⟨4,11⟩ ⟨184,-24⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,6⟩ ⟨128,56⟩ ⟨0,0⟩ 4) (.leaf ⟨1,1⟩ ⟨42,-12⟩ ⟨0,0⟩ 4)))
private theorem c_16 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-32768) (933888) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨5,7⟩ ⟨192,-32⟩ ⟨0,0⟩ 5) (.leaf ⟨1,2⟩ ⟨70,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3))
private theorem c_17 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-32768) (933888) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-32768) (933888) (32768) (16384) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-32768) (933888) (32768) (16384) t_19 = true := combine_splitY2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨87,36⟩ ⟨0,0⟩ 4)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨162,-22⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨15,4⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,6⟩ ⟨104,48⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨85,18⟩ ⟨0,0⟩ 3)))))
private theorem c_20 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-49152) (966656) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨96,48⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨31,8⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,6⟩ ⟨104,56⟩ ⟨0,0⟩ 5) (.leaf ⟨1,2⟩ ⟨58,6⟩ ⟨0,0⟩ 3)))))
private theorem c_21 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-16384) (966656) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-32768) (966656) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-32768) (950272) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX3 t_12 t_23
private theorem c_24 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-65536) (950272) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_12 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨178,-18⟩ ⟨1,-5⟩ 3) .skip) (.leaf ⟨5,12⟩ ⟨162,-12⟩ ⟨1,-5⟩ 4)) (.leaf ⟨5,11⟩ ⟨120,-6⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨5,15⟩ ⟨160,-12⟩ ⟨1,-5⟩ 5) (.leaf ⟨6,12⟩ ⟨180,-10⟩ ⟨1,-6⟩ 3)) (.leaf ⟨5,11⟩ ⟨132,-12⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_25 : checkTwoVarTree true (475136) (794624) (16384) (8192) (-98304) (950272) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,8⟩ ⟨170,38⟩ ⟨1,-4⟩ 3) (.leaf ⟨2,3⟩ ⟨102,-7⟩ ⟨0,-2⟩ 3)) (.leaf ⟨5,11⟩ ⟨184,-32⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨194,16⟩ ⟨1,-8⟩ 2) .skip))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,10⟩ ⟨204,34⟩ ⟨2,-7⟩ 4)))))
private theorem c_26 : checkTwoVarTree true (475136) (811008) (16384) (8192) (-98304) (950272) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-98304) (950272) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨2,4⟩ ⟨79,6⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨132,16⟩ ⟨1,-5⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨80,16⟩ ⟨1,-3⟩ 3)))))
private theorem c_28 : checkTwoVarTree true (507904) (794624) (16384) (8192) (-98304) (950272) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨3,3⟩ ⟨176,-52⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨148,-16⟩ ⟨-1,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨51,-1⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨53,-7⟩ ⟨0,-2⟩ 4)) (.splitX2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,12⟩ ⟨196,84⟩ ⟨0,0⟩ 3))))
private theorem c_29 : checkTwoVarTree true (507904) (811008) (16384) (8192) (-98304) (950272) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-98304) (950272) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-98304) (950272) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨116,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨5,11⟩ ⟨152,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,11⟩ ⟨136,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨176,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨160,-20⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨182,-8⟩ ⟨0,0⟩ 3))))))
private theorem c_32 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-32768) (950272) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.leaf ⟨2,3⟩ ⟨66,-2⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨2,6⟩ ⟨164,38⟩ ⟨2,-7⟩ 6) (.leaf ⟨4,11⟩ ⟨172,4⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_33 : checkTwoVarTree true (507904) (794624) (16384) (8192) (-32768) (950272) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.leaf ⟨5,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨184,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨6,5⟩ ⟨146,-68⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,11⟩ ⟨212,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨4,3⟩ ⟨160,-64⟩ ⟨0,0⟩ 3))))
private theorem c_34 : checkTwoVarTree true (507904) (811008) (16384) (8192) (-32768) (950272) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-32768) (950272) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-32768) (950272) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := .splitX3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-65536) (950272) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨44,-8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨106,46⟩ ⟨1,-4⟩ 4)) (.leaf ⟨4,11⟩ ⟨160,-16⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨0,12⟩ ⟨192,44⟩ ⟨2,-5⟩ 6) (.leaf ⟨4,11⟩ ⟨164,-28⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,6⟩ ⟨88,44⟩ ⟨0,0⟩ 4))))
private theorem c_38 : checkTwoVarTree true (475136) (827392) (16384) (8192) (-98304) (950272) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨18,4⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨55,3⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,6⟩ ⟨148,90⟩ ⟨0,0⟩ 5)))
private theorem c_39 : checkTwoVarTree true (475136) (843776) (16384) (8192) (-98304) (950272) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-98304) (950272) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨214,4⟩ ⟨1,-6⟩ 3) (.leaf ⟨1,2⟩ ⟨56,4⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,2⟩ ⟨68,6⟩ ⟨0,0⟩ 4))) (.leaf ⟨3,2⟩ ⟨200,-48⟩ ⟨0,0⟩ 5))
private theorem c_41 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-98304) (950272) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-98304) (950272) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨176,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,6⟩ ⟨102,56⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨200,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨5,4⟩ ⟨136,-56⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨4,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨50,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨4,3⟩ ⟨200,-72⟩ ⟨0,0⟩ 3))))
private theorem c_43 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-32768) (950272) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,3⟩ ⟨200,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨5,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 5)) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3))
private theorem c_44 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-32768) (950272) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-32768) (950272) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX3 t_42 t_45
private theorem c_46 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-65536) (950272) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitY2 t_37 t_46
private theorem c_47 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-65536) (950272) (65536) (32768) t_47 = true := combine_splitY2 (by decide) c_37 c_46
private def t_48 : TwoVarTree := .splitX2 t_24 t_47
private theorem c_48 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-65536) (950272) (65536) (32768) t_48 = true := combine_splitX2 (by decide) c_24 c_47
private def t_49 : TwoVarTree := (.splitY3 (.leaf ⟨1,6⟩ ⟨192,60⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,4⟩ ⟨56,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨60,5⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨-3,12⟩ ⟨160,72⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,12⟩ ⟨198,76⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨18,3⟩ ⟨0,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (409600) (860160) (16384) (8192) (-98304) (950272) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.leaf ⟨1,3⟩ ⟨200,84⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨-3,8⟩ ⟨168,86⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨57,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨72,9⟩ ⟨0,0⟩ 4)))
private theorem c_50 : checkTwoVarTree true (409600) (876544) (16384) (8192) (-98304) (950272) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-98304) (950272) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨38,9⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨60,3⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,5⟩ ⟨134,84⟩ ⟨0,0⟩ 5))) (.leaf ⟨0,5⟩ ⟨212,72⟩ ⟨0,0⟩ 5))
private theorem c_52 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-98304) (950272) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-98304) (950272) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨184,84⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨35,6⟩ ⟨0,0⟩ 5) (.leaf ⟨0,4⟩ ⟨85,18⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,10⟩ ⟨198,68⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,6⟩ ⟨144,76⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨1,3⟩ ⟨208,64⟩ ⟨6,-1⟩ 2) (.splitX3 (.leaf ⟨1,4⟩ ⟨200,72⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨204,-60⟩ ⟨1,-1⟩ 4))))
private theorem c_54 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-32768) (950272) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨2,5⟩ ⟨192,64⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,24⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,2⟩ ⟨216,-12⟩ ⟨4,-3⟩ 3)))
private theorem c_55 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-32768) (950272) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-32768) (950272) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_53 t_56
private theorem c_57 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-65536) (950272) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨200,60⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨2,1⟩ ⟨212,-68⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨200,52⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨204,32⟩ ⟨2,-1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨6,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))
private theorem c_58 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-65536) (950272) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-65536) (950272) (65536) (32768) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨184,84⟩ ⟨0,0⟩ 8) (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2)) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 5) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3)))
private theorem c_60 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-65536) (950272) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-44⟩ ⟨4,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_61 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-65536) (950272) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-65536) (950272) (65536) (32768) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-65536) (950272) (65536) (32768) t_63 = true := combine_splitX2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := .splitY2 t_48 t_63
private theorem c_64 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-65536) (950272) (65536) (32768) t_64 = true := combine_splitY2 (by decide) c_48 c_63
private def t_65 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,2⟩ ⟨216,0⟩ ⟨1,-8⟩ 3)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨192,8⟩ ⟨1,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨212,-8⟩ ⟨1,-6⟩ 3)) (.splitX2 (.leaf ⟨0,4⟩ ⟨73,18⟩ ⟨0,0⟩ 6) (.leaf ⟨1,2⟩ ⟨57,4⟩ ⟨0,0⟩ 3)))))) .skip))
private theorem c_65 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-98304) (1015808) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨39,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨57,3⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,9⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨55,9⟩ ⟨0,0⟩ 3)))))
private theorem c_66 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-98304) (999424) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨204,60⟩ ⟨3,-3⟩ 3)) (.leaf ⟨-2,4⟩ ⟨130,74⟩ ⟨1,-2⟩ 4)) (.splitX2 (.leaf ⟨1,6⟩ ⟨168,28⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨31,3⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨0,1⟩ ⟨67,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,8⟩ ⟨218,26⟩ ⟨8,-5⟩ 6)))
private theorem c_67 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-98304) (999424) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,2⟩ ⟨73,6⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨0,4⟩ ⟨216,78⟩ ⟨5,-1⟩ 4))
private theorem c_68 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-98304) (999424) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-98304) (999424) (32768) (16384) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-98304) (999424) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))))
private theorem c_71 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-98304) (1032192) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-98304) (1015808) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨77,6⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨92,16⟩ ⟨1,-4⟩ 5)) (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨55,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨58,5⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨62,9⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨200,70⟩ ⟨5,-6⟩ 6)) .skip))
private theorem c_73 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-98304) (1015808) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨72,6⟩ ⟨0,0⟩ 4) (.leaf ⟨2,2⟩ ⟨148,-6⟩ ⟨1,-1⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,2⟩ ⟨152,18⟩ ⟨3,-3⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨72,9⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))))
private theorem c_74 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-98304) (1015808) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-98304) (1015808) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨212,68⟩ ⟨7,-6⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨2,4⟩ ⟨216,48⟩ ⟨7,-6⟩ 3) (.leaf ⟨2,4⟩ ⟨212,58⟩ ⟨7,-5⟩ 3))))
private theorem c_76 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-98304) (1015808) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨150,-10⟩ ⟨3,-7⟩ 3) (.leaf ⟨2,4⟩ ⟨214,54⟩ ⟨7,-6⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨7,-6⟩ 3)))
private theorem c_77 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-98304) (1015808) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-98304) (1015808) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-98304) (1015808) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX2 t_72 t_79
private theorem c_80 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-98304) (1015808) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_72 c_79
private def t_81 : TwoVarTree := .splitY2 t_65 t_80
private theorem c_81 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-98304) (1015808) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_65 c_80
private def t_82 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨108,52⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-1,6⟩ ⟨126,56⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨77,20⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.leaf ⟨-1,9⟩ ⟨164,86⟩ ⟨0,0⟩ 6))) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨55,3⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨66,1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,2⟩ ⟨57,3⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))))) .skip))
private theorem c_82 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-32768) (1015808) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨55,9⟩ ⟨0,0⟩ 4) (.leaf ⟨1,2⟩ ⟨73,6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,2⟩ ⟨60,9⟩ ⟨0,0⟩ 3) (.leaf ⟨1,1⟩ ⟨64,-1⟩ ⟨0,0⟩ 3))))) .skip)
private theorem c_83 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-32768) (1015808) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨32,3⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5))) .skip) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨210,-60⟩ ⟨2,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨154,50⟩ ⟨5,-1⟩ 3)) .skip))
private theorem c_84 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-32768) (1015808) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-52⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨216,-36⟩ ⟨2,-1⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-44⟩ ⟨6,-5⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨2,4⟩ ⟨208,-28⟩ ⟨4,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))))
private theorem c_85 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-32768) (1015808) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-32768) (1015808) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_83 t_86
private theorem c_87 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-32768) (1015808) (32768) (32768) t_87 = true := combine_splitY2 (by decide) c_83 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,4⟩ ⟨104,-10⟩ ⟨0,0⟩ 5) (.leaf ⟨1,2⟩ ⟨73,6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,2⟩ ⟨68,3⟩ ⟨0,0⟩ 4) (.leaf ⟨2,5⟩ ⟨200,72⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨2,8⟩ ⟨212,42⟩ ⟨7,-5⟩ 5) (.leaf ⟨2,6⟩ ⟨214,40⟩ ⟨6,-3⟩ 4)) .skip))
private theorem c_88 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-32768) (1015808) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨2,8⟩ ⟨218,48⟩ ⟨7,-6⟩ 4) (.leaf ⟨0,4⟩ ⟨208,56⟩ ⟨7,-5⟩ 4)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨214,30⟩ ⟨5,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,4⟩ ⟨102,43⟩ ⟨4,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))))
private theorem c_89 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-32768) (1015808) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-32768) (1015808) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,4⟩ ⟨212,8⟩ ⟨8,-5⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨2,4⟩ ⟨148,8⟩ ⟨3,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,4⟩ ⟨214,14⟩ ⟨6,-3⟩ 6)))
private theorem c_91 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-32768) (1015808) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨2,4⟩ ⟨218,42⟩ ⟨7,-5⟩ 3) (.leaf ⟨2,4⟩ ⟨204,40⟩ ⟨8,-5⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨7,-5⟩ 3)))
private theorem c_92 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-32768) (1015808) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-32768) (1015808) (32768) (32768) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_90 t_93
private theorem c_94 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-32768) (1015808) (32768) (32768) t_94 = true := combine_splitY2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := .splitX2 t_87 t_94
private theorem c_95 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-32768) (1015808) (32768) (32768) t_95 = true := combine_splitX2 (by decide) c_87 c_94
private def t_96 : TwoVarTree := .splitY2 t_82 t_95
private theorem c_96 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-32768) (1015808) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_82 c_95
private def t_97 : TwoVarTree := .splitX3 t_81 t_96
private theorem c_97 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-65536) (1015808) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_81 c_96
private def t_98 : TwoVarTree := .splitY3 t_64 t_97
private theorem c_98 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-65536) (983040) (65536) (65536) t_98 = true := combine_splitY3 (by decide) c_64 c_97

def s3_tree_298 : TwoVarTree := t_98
theorem s3_cert_298 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-65536) (983040) (65536) (65536) s3_tree_298 = true := c_98

end DualSmale
