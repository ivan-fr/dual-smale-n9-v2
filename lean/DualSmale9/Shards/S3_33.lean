import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨18,-127⟩ 4) (.leaf ⟨25,126⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 3) (.splitY3 (.leaf ⟨8,43⟩ ⟨0,0⟩ ⟨66,-2⟩ 3) (.leaf ⟨6,13⟩ ⟨1,0⟩ ⟨154,-16⟩ 7)))))
private theorem c_0 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (425984) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 3) (.splitY3 (.leaf ⟨9,44⟩ ⟨0,0⟩ ⟨68,0⟩ 3) (.leaf ⟨-1,75⟩ ⟨0,0⟩ ⟨130,10⟩ 5))))
private theorem c_1 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (491520) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (491520) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨17,60⟩ ⟨0,0⟩ ⟨112,-16⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨148,16⟩ 4) (.leaf ⟨6,12⟩ ⟨1,0⟩ ⟨172,6⟩ 4)) (.leaf ⟨15,62⟩ ⟨0,0⟩ ⟨128,0⟩ 6)))
private theorem c_3 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (475136) (835584) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨7,61⟩ ⟨0,1⟩ ⟨144,0⟩ 4) (.splitX2 (.leaf ⟨2,12⟩ ⟨1,0⟩ ⟨144,24⟩ 3) (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨160,20⟩ 3))) (.splitY2 (.leaf ⟨7,12⟩ ⟨1,0⟩ ⟨176,-2⟩ 5) (.leaf ⟨3,10⟩ ⟨1,0⟩ ⟨162,24⟩ 5)))
private theorem c_4 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (507904) (835584) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (491520) (835584) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (491520) (835584) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (491520) (819200) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitX3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (458752) (819200) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (458752) (819200) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitX3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨19,-127⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,-125⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,-127⟩ 3) (.splitY3 (.leaf ⟨12,37⟩ ⟨0,0⟩ ⟨65,-12⟩ 3) (.leaf ⟨3,31⟩ ⟨0,0⟩ ⟨62,-4⟩ 4))))
private theorem c_10 : checkTwoVarTree true (-950272) (475136) (32768) (16384) (425984) (819200) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨64,-3⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨17,102⟩ ⟨0,0⟩ ⟨144,8⟩ 6))) .skip) (.splitX3 (.leaf ⟨-6,91⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY3 (.leaf ⟨8,28⟩ ⟨1,0⟩ ⟨168,-16⟩ 3) (.leaf ⟨3,31⟩ ⟨0,0⟩ ⟨66,-6⟩ 4)))))
private theorem c_11 : checkTwoVarTree true (-950272) (507904) (32768) (16384) (425984) (819200) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (425984) (819200) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-128⟩ 2)) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-128⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨18,77⟩ ⟨0,0⟩ ⟨130,-12⟩ 3) (.splitX2 .skip (.leaf ⟨9,45⟩ ⟨0,0⟩ ⟨80,-6⟩ 3))) (.splitY2 (.leaf ⟨3,60⟩ ⟨0,1⟩ ⟨136,6⟩ 4) (.leaf ⟨9,61⟩ ⟨0,0⟩ ⟨128,-8⟩ 6))))
private theorem c_13 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (491520) (802816) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,61⟩ ⟨0,0⟩ ⟨120,0⟩ 7) (.leaf ⟨15,62⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨7,63⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨3,9⟩ ⟨1,0⟩ ⟨162,24⟩ 5)))
private theorem c_14 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (491520) (835584) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (491520) (819200) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX3 t_12 t_15
private theorem c_16 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (458752) (819200) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitX2 t_9 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (458752) (819200) (65536) (32768) t_17 = true := combine_splitX2 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitY2 t_8 t_17
private theorem c_18 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (458752) (819200) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_8 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨7,32⟩ ⟨0,0⟩ ⟨34,-2⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨10,-63⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-125⟩ 3)) (.splitX3 (.leaf ⟨54,0⟩ ⟨0,0⟩ ⟨11,-63⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 3))))
private theorem c_19 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (802816) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-127⟩ 3) (.splitY3 (.leaf ⟨10,91⟩ ⟨0,0⟩ ⟨140,4⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-17,-127⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 3) (.splitY3 (.leaf ⟨15,95⟩ ⟨0,0⟩ ⟨148,-2⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-14,-127⟩ 3))))
private theorem c_20 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (425984) (835584) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨88,12⟩ ⟨0,0⟩ ⟨29,-143⟩ 3) (.leaf ⟨13,62⟩ ⟨0,0⟩ ⟨120,-16⟩ 4)) (.splitY3 (.leaf ⟨13,76⟩ ⟨0,0⟩ ⟨136,-8⟩ 4) (.splitY2 (.leaf ⟨7,62⟩ ⟨0,0⟩ ⟨126,-2⟩ 4) (.leaf ⟨7,62⟩ ⟨0,0⟩ ⟨132,-14⟩ 5))))
private theorem c_21 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (425984) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,23⟩ ⟨0,0⟩ ⟨37,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 2)) (.splitY3 (.leaf ⟨-3,77⟩ ⟨0,0⟩ ⟨134,16⟩ 4) (.splitY2 (.leaf ⟨4,31⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨146,26⟩ 3))))
private theorem c_22 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (425984) (835584) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (425984) (835584) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (835584) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY3 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (819200) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-3,-128⟩ 3) (.splitY3 (.leaf ⟨7,20⟩ ⟨0,0⟩ ⟨32,-4⟩ 3) (.leaf ⟨-9,75⟩ ⟨0,0⟩ ⟨128,24⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨31,120⟩ ⟨0,0⟩ ⟨160,0⟩ 3) (.leaf ⟨17,91⟩ ⟨0,0⟩ ⟨144,-8⟩ 4)) (.splitY3 (.leaf ⟨3,44⟩ ⟨0,0⟩ ⟨66,6⟩ 3) (.leaf ⟨-2,75⟩ ⟨0,0⟩ ⟨128,12⟩ 5))))
private theorem c_26 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (491520) (802816) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨31,90⟩ ⟨0,0⟩ ⟨144,-18⟩ 3) (.leaf ⟨1,77⟩ ⟨0,0⟩ ⟨136,14⟩ 4)) (.splitY3 (.leaf ⟨10,45⟩ ⟨0,0⟩ ⟨80,-4⟩ 4) (.splitY2 (.leaf ⟨5,16⟩ ⟨1,0⟩ ⟨164,30⟩ 6) (.leaf ⟨11,61⟩ ⟨0,0⟩ ⟨128,-14⟩ 6))))
private theorem c_27 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (491520) (802816) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨35,90⟩ ⟨0,0⟩ ⟨144,-24⟩ 3) (.leaf ⟨3,77⟩ ⟨0,0⟩ ⟨136,8⟩ 4)) (.splitY3 (.leaf ⟨11,45⟩ ⟨0,0⟩ ⟨80,-6⟩ 4) (.splitY2 (.leaf ⟨12,61⟩ ⟨0,0⟩ ⟨120,-12⟩ 5) (.leaf ⟨12,61⟩ ⟨0,0⟩ ⟨128,-16⟩ 8))))
private theorem c_28 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (491520) (802816) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (491520) (802816) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (802816) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-128⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨16,61⟩ ⟨0,0⟩ ⟨128,-16⟩ 5) (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨60,-16⟩ 4)) (.splitX2 (.leaf ⟨8,39⟩ ⟨0,0⟩ ⟨84,-12⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5))))
private theorem c_31 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (475136) (835584) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leaf ⟨5,16⟩ ⟨1,0⟩ ⟨174,26⟩ 3) (.leaf ⟨9,62⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨3,32⟩ ⟨0,0⟩ ⟨64,0⟩ 8) (.leaf ⟨4,15⟩ ⟨1,0⟩ ⟨188,42⟩ 4)))
private theorem c_32 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (507904) (835584) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (491520) (835584) (32768) (16384) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,95⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6) .skip)) .skip))
private theorem c_34 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (491520) (835584) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (491520) (835584) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨18,61⟩ ⟨0,0⟩ ⟨128,-18⟩ 6) (.leaf ⟨1,61⟩ ⟨0,0⟩ ⟨128,8⟩ 5)) (.splitY2 (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨9,14⟩ ⟨1,0⟩ ⟨168,-42⟩ 3))) (.splitY3 (.leaf ⟨8,63⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨4,15⟩ ⟨1,0⟩ ⟨200,20⟩ 5)))
private theorem c_36 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (491520) (835584) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨3,61⟩ ⟨0,0⟩ ⟨120,2⟩ 5) (.leaf ⟨9,31⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.leaf ⟨5,17⟩ ⟨1,0⟩ ⟨154,14⟩ 3)) (.splitY3 (.leaf ⟨10,63⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨4,17⟩ ⟨1,0⟩ ⟨216,54⟩ 5)))
private theorem c_37 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (491520) (835584) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (491520) (835584) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (835584) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY3 t_30 t_39
private theorem c_40 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (819200) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_30 c_39
private def t_41 : TwoVarTree := .splitX3 t_25 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (458752) (819200) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_25 c_40
private def t_42 : TwoVarTree := .splitX2 t_18 t_41
private theorem c_42 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (458752) (819200) (65536) (32768) t_42 = true := combine_splitX2 (by decide) c_18 c_41
private def t_43 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨13,62⟩ ⟨0,0⟩ ⟨118,-22⟩ 5) (.leaf ⟨11,64⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨3,62⟩ ⟨0,0⟩ ⟨124,-12⟩ 4) (.leaf ⟨2,31⟩ ⟨0,0⟩ ⟨64,-2⟩ 4)) (.leaf ⟨4,63⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨1,7⟩ ⟨1,0⟩ ⟨158,30⟩ 5))))
private theorem c_43 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (425984) (868352) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨-3,63⟩ ⟨0,0⟩ ⟨136,6⟩ 7) (.splitY2 (.leaf ⟨1,11⟩ ⟨1,-1⟩ ⟨168,-14⟩ 5) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨122,2⟩ 3))) (.splitY3 (.leaf ⟨3,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨1,7⟩ ⟨1,0⟩ ⟨160,24⟩ 3) (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨136,16⟩ 4))))))
private theorem c_44 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (425984) (868352) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (425984) (868352) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .skip
private theorem c_46 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (425984) (901120) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.leaf ⟨-2,15⟩ ⟨1,0⟩ ⟨178,46⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨3,6⟩ ⟨1,0⟩ ⟨150,6⟩ 2) (.leafQ3 5)) (.leafQ3 5)))
private theorem c_47 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (409600) (901120) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨140,0⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨150,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨160,0⟩ 6)) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨144,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨144,16⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨152,0⟩ 4) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨154,16⟩ 5)) (.leafQ3 4)))
private theorem c_48 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (442368) (901120) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (425984) (901120) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (425984) (901120) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨118,6⟩ 3) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨130,6⟩ 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨156,2⟩ 5) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨138,18⟩ 5)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨138,6⟩ 3))))
private theorem c_51 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (425984) (901120) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (425984) (901120) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_45 t_52
private theorem c_53 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (425984) (884736) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_45 c_52
private def t_54 : TwoVarTree := .skip
private theorem c_54 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (491520) (868352) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨13,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨0,3⟩ ⟨1,0⟩ ⟨144,42⟩ 4) (.leaf ⟨0,3⟩ ⟨1,0⟩ ⟨150,54⟩ 4))) (.leaf ⟨5,7⟩ ⟨1,0⟩ ⟨186,-20⟩ 4))
private theorem c_55 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (475136) (868352) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨3,10⟩ ⟨1,0⟩ ⟨170,32⟩ 5) (.leaf ⟨1,6⟩ ⟨1,0⟩ ⟨172,32⟩ 5)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨2,3⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨0,2⟩ ⟨1,-1⟩ ⟨130,0⟩ 3)) (.splitX3 (.leaf ⟨2,2⟩ ⟨1,-1⟩ ⟨148,0⟩ 3) (.leaf ⟨2,2⟩ ⟨1,-1⟩ ⟨160,0⟩ 3))) (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4))))
private theorem c_56 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (507904) (868352) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (491520) (868352) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (491520) (868352) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨8,9⟩ ⟨1,0⟩ ⟨158,-54⟩ 4) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 5))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨152,0⟩ 4))) (.splitY2 (.leafQ3 5) (.leaf ⟨3,7⟩ ⟨1,0⟩ ⟨154,18⟩ 3)))))
private theorem c_59 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (491520) (868352) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (491520) (868352) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨130,0⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨150,0⟩ 5)) (.leaf ⟨4,8⟩ ⟨1,0⟩ ⟨138,2⟩ 2)) (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨184,56⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨2,4⟩ ⟨1,-1⟩ ⟨166,0⟩ 6)) (.leaf ⟨4,7⟩ ⟨1,0⟩ ⟨218,2⟩ 3)) (.leaf ⟨5,8⟩ ⟨1,0⟩ ⟨218,16⟩ 3))))
private theorem c_61 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (491520) (901120) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 6) (.leaf ⟨2,5⟩ ⟨1,0⟩ ⟨196,24⟩ 3)) (.splitY3 (.leaf ⟨6,7⟩ ⟨1,0⟩ ⟨204,-34⟩ 3) (.leafQ3 3))))
private theorem c_62 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (491520) (901120) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (491520) (901120) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (491520) (884736) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitX3 t_53 t_64
private theorem c_65 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (458752) (884736) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_53 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-26,-125⟩ 4) (.splitY2 (.leaf ⟨3,16⟩ ⟨0,0⟩ ⟨32,0⟩ 5) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨134,6⟩ 4))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨5,63⟩ ⟨0,0⟩ ⟨128,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.leaf ⟨5,63⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨2,13⟩ ⟨1,0⟩ ⟨190,36⟩ 5)))
private theorem c_66 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (425984) (868352) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨12,63⟩ ⟨0,0⟩ ⟨118,-24⟩ 6) (.splitY2 .skip (.leaf ⟨8,23⟩ ⟨1,0⟩ ⟨192,-32⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨6,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 .skip (.leaf ⟨2,15⟩ ⟨1,0⟩ ⟨204,64⟩ 4))))
private theorem c_67 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (425984) (868352) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (425984) (868352) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨7,32⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitY2 (.leaf ⟨2,10⟩ ⟨1,0⟩ ⟨166,18⟩ 3) (.leaf ⟨1,5⟩ ⟨1,-1⟩ ⟨184,0⟩ 4))) (.splitY3 (.leaf ⟨5,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨1,8⟩ ⟨1,0⟩ ⟨176,32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 8)) (.splitX2 (.leafQ3 4) (.leafQ3 5)))))
private theorem c_69 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (425984) (868352) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.leaf ⟨7,32⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨10,37⟩ ⟨0,-1⟩ ⟨162,-54⟩ 4) (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨186,48⟩ 3)) (.splitX2 (.leaf ⟨2,29⟩ ⟨0,-1⟩ ⟨132,-20⟩ 5) (.leaf ⟨0,31⟩ ⟨0,-1⟩ ⟨142,-10⟩ 6))))
private theorem c_70 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (409600) (868352) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.leaf ⟨3,32⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY2 (.leaf ⟨1,12⟩ ⟨1,0⟩ ⟨154,58⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-4⟩ ⟨128,0⟩ 8) (.leaf ⟨3,12⟩ ⟨1,0⟩ ⟨196,40⟩ 3))))
private theorem c_71 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (442368) (868352) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (425984) (868352) (32768) (16384) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (425984) (868352) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitY2 t_68 t_73
private theorem c_74 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (868352) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_68 c_73
private def t_75 : TwoVarTree := (.splitY3 (.leaf ⟨2,13⟩ ⟨1,0⟩ ⟨192,18⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 5) .skip) (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨178,6⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨190,32⟩ 3))))
private theorem c_75 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (409600) (901120) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,8⟩ ⟨1,0⟩ ⟨200,50⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨172,16⟩ 3) (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨164,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leafQ3 5)))
private theorem c_76 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (442368) (901120) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (425984) (901120) (32768) (16384) t_77 = true := combine_splitX3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .skip
private theorem c_78 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (425984) (901120) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (425984) (901120) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨1,-2⟩ ⟨154,6⟩ 4) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨170,30⟩ 3)) (.leaf ⟨0,3⟩ ⟨1,-1⟩ ⟨186,20⟩ 4)) (.leafQ3 8)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 5)) (.leafQ3 4)) (.leaf ⟨-2,7⟩ ⟨1,0⟩ ⟨196,72⟩ 4)))
private theorem c_80 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (425984) (901120) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨196,48⟩ 5) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.leafQ3 3))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨1,-1⟩ ⟨196,48⟩ 4) .skip) (.leafQ3 5)) (.leaf ⟨0,9⟩ ⟨1,0⟩ ⟨210,86⟩ 4)))
private theorem c_81 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (425984) (901120) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (425984) (901120) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_79 t_82
private theorem c_83 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (901120) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_79 c_82
private def t_84 : TwoVarTree := .splitY3 t_74 t_83
private theorem c_84 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (884736) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_74 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨4,15⟩ ⟨1,0⟩ ⟨154,18⟩ 3) (.leaf ⟨3,11⟩ ⟨1,0⟩ ⟨208,34⟩ 5)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨158,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨188,-16⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4))))
private theorem c_85 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (491520) (868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,22⟩ ⟨1,0⟩ ⟨218,2⟩ 4) .skip) .skip)
private theorem c_86 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (491520) (868352) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (491520) (868352) (32768) (16384) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY3 (.leaf ⟨8,11⟩ ⟨1,0⟩ ⟨180,-32⟩ 4) (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 4)) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_88 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (475136) (868352) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨154,16⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leafQ3 3)))
private theorem c_89 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (507904) (868352) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (491520) (868352) (32768) (16384) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,15⟩ ⟨1,0⟩ ⟨202,-20⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 4) .skip))) (.splitY3 (.splitY2 (.leaf ⟨5,11⟩ ⟨1,-1⟩ ⟨218,18⟩ 6) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.splitY2 .skip (.leaf ⟨7,14⟩ ⟨1,0⟩ ⟨218,-10⟩ 3))))
private theorem c_91 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (491520) (868352) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (491520) (868352) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitY2 t_87 t_92
private theorem c_93 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (868352) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_87 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨1,7⟩ ⟨1,0⟩ ⟨208,78⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) .skip)) .skip)
private theorem c_94 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (491520) (901120) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨3,7⟩ ⟨1,0⟩ ⟨194,46⟩ 3)) (.leaf ⟨0,1⟩ ⟨1,-1⟩ ⟨210,22⟩ 4)) (.splitY3 (.leaf ⟨4,9⟩ ⟨1,0⟩ ⟨218,6⟩ 3) (.leaf ⟨0,4⟩ ⟨1,-1⟩ ⟨178,64⟩ 6))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,11⟩ ⟨1,0⟩ ⟨216,78⟩ 3)) .skip) .skip))
private theorem c_95 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (491520) (901120) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (901120) (32768) (16384) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY3 t_93 t_96
private theorem c_97 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (884736) (32768) (32768) t_97 = true := combine_splitY3 (by decide) c_93 c_96
private def t_98 : TwoVarTree := .splitX3 t_84 t_97
private theorem c_98 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (458752) (884736) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_84 c_97
private def t_99 : TwoVarTree := .splitX2 t_65 t_98
private theorem c_99 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (458752) (884736) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_65 c_98
private def t_100 : TwoVarTree := .splitY3 t_42 t_99
private theorem c_100 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (458752) (851968) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_42 c_99

def s3_tree_33 : TwoVarTree := t_100
theorem s3_cert_33 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (458752) (851968) (65536) (65536) s3_tree_33 = true := c_100

end DualSmale
