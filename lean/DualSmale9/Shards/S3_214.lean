import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨-12,-127⟩ ⟨0,0⟩ 3)))) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨13,106⟩ ⟨144,-24⟩ ⟨0,0⟩ 8) (.leaf ⟨-3,79⟩ ⟨114,-2⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨112,-14⟩ ⟨-24,-143⟩ ⟨0,0⟩ 4) (.leaf ⟨7,22⟩ ⟨154,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨11,88⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_0 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-884736) (409600) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-5,47⟩ ⟨176,20⟩ ⟨1,1⟩ 4))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,83⟩ ⟨128,-2⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,9⟩ ⟨116,-8⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨-10,85⟩ ⟨144,16⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨4,7⟩ ⟨116,-4⟩ ⟨1,-1⟩ 6) (.leaf ⟨4,8⟩ ⟨126,0⟩ ⟨1,-1⟩ 3)))))))
private theorem c_1 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-884736) (442368) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-884736) (425984) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,16⟩ ⟨138,6⟩ ⟨1,0⟩ 3))))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨3,54⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨6,24⟩ ⟨136,8⟩ ⟨1,0⟩ 4) (.leaf ⟨1,26⟩ ⟨144,30⟩ ⟨1,0⟩ 4))) (.splitY2 (.leaf ⟨20,64⟩ ⟨218,4⟩ ⟨1,1⟩ 3) (.leaf ⟨17,88⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_3 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-884736) (409600) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨7,23⟩ ⟨144,-16⟩ ⟨1,0⟩ 5)) (.leaf ⟨6,22⟩ ⟨168,12⟩ ⟨1,0⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨5,16⟩ ⟨144,0⟩ ⟨1,0⟩ 4) (.leaf ⟨5,16⟩ ⟨154,8⟩ ⟨1,0⟩ 3)) (.leaf ⟨8,31⟩ ⟨60,-16⟩ ⟨0,0⟩ 4)))
private theorem c_4 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-884736) (409600) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨7,19⟩ ⟨152,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨3,19⟩ ⟨160,26⟩ ⟨1,0⟩ 4)) (.leaf ⟨9,62⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨3,16⟩ ⟨176,24⟩ ⟨1,0⟩ 7) (.leaf ⟨2,16⟩ ⟨210,82⟩ ⟨1,0⟩ 3)))
private theorem c_5 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-884736) (409600) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-884736) (409600) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-884736) (409600) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,14⟩ ⟨144,6⟩ ⟨1,0⟩ 3))) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨7,16⟩ ⟨152,-4⟩ ⟨1,0⟩ 5)) (.splitX2 (.leaf ⟨5,16⟩ ⟨156,0⟩ ⟨1,0⟩ 3) (.leaf ⟨3,15⟩ ⟨166,20⟩ ⟨1,0⟩ 3)))))
private theorem c_8 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-901120) (442368) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,19⟩ ⟨132,6⟩ ⟨1,0⟩ 6))) (.splitY2 (.splitX2 .skip (.leaf ⟨8,29⟩ ⟨154,-4⟩ ⟨1,0⟩ 5)) (.splitX2 (.leaf ⟨5,27⟩ ⟨160,4⟩ ⟨1,0⟩ 4) (.leaf ⟨6,20⟩ ⟨168,18⟩ ⟨1,0⟩ 4))))
private theorem c_9 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-868352) (442368) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨5,14⟩ ⟨130,16⟩ ⟨1,0⟩ 4) (.leaf ⟨8,17⟩ ⟨156,0⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,8⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨138,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨2,3⟩ ⟨148,0⟩ ⟨1,-1⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨6,16⟩ ⟨164,24⟩ ⟨1,0⟩ 3) (.leaf ⟨5,12⟩ ⟨140,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨4,15⟩ ⟨194,56⟩ ⟨1,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-868352) (442368) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-868352) (442368) (16384) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-884736) (442368) (32768) (16384) t_12 = true := combine_splitX3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY3 t_7 t_12
private theorem c_13 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-884736) (425984) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitX2 t_2 t_13
private theorem c_14 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-884736) (425984) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_2 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨4,-21⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨28,68⟩ ⟨160,-36⟩ ⟨1,0⟩ 5))) (.splitY3 (.leaf ⟨22,123⟩ ⟨128,-4⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨108,-6⟩ ⟨0,-119⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,56⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_15 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-819200) (425984) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨100,8⟩ ⟨38,-125⟩ ⟨1,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨60,8⟩ ⟨13,-64⟩ ⟨0,0⟩ 3)) (.leaf ⟨112,2⟩ ⟨29,-125⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨24,101⟩ ⟨128,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 4)))
private theorem c_16 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-819200) (425984) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-819200) (425984) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨104,10⟩ ⟨29,-126⟩ ⟨0,0⟩ 3) (.leaf ⟨0,125⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨5,93⟩ ⟨144,8⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,88⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨128,0⟩ ⟨-12,-127⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨-14,-127⟩ ⟨0,0⟩ 3)))
private theorem c_18 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-819200) (425984) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-819200) (425984) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨5,61⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨12,29⟩ ⟨218,20⟩ ⟨1,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨0,79⟩ ⟨144,20⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨6,25⟩ ⟨218,62⟩ ⟨1,0⟩ 4)))
private theorem c_20 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-819200) (425984) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-819200) (425984) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX3 t_14 t_21
private theorem c_22 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-851968) (425984) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_14 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨-4,45⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨134,-12⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨2,7⟩ ⟨126,-8⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,2⟩ ⟨130,0⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,3⟩ ⟨156,16⟩ ⟨1,-1⟩ 7)))
private theorem c_23 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-884736) (409600) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨140,0⟩ ⟨1,-1⟩ 3)))) .skip) (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,5⟩ ⟨124,0⟩ ⟨1,-1⟩ 4) .skip) (.leaf ⟨1,4⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨1,9⟩ ⟨126,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨-2,37⟩ ⟨72,-2⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨4,6⟩ ⟨154,-14⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨158,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-5,63⟩ ⟨150,20⟩ ⟨0,0⟩ 5))))
private theorem c_24 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-884736) (442368) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-884736) (425984) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,40⟩ ⟨210,24⟩ ⟨1,1⟩ 2)) (.leaf ⟨7,39⟩ ⟨216,8⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨-9,40⟩ ⟨218,40⟩ ⟨1,1⟩ 3)) .skip) (.leaf ⟨6,13⟩ ⟨140,2⟩ ⟨1,0⟩ 3)))
private theorem c_26 : checkTwoVarTree true (442368) (860160) (16384) (8192) (-884736) (425984) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,5⟩ ⟨142,-8⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨140,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,8⟩ ⟨130,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨2,11⟩ ⟨188,44⟩ ⟨1,0⟩ 3)))
private theorem c_27 : checkTwoVarTree true (442368) (876544) (16384) (8192) (-884736) (425984) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-884736) (425984) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-884736) (425984) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨12,63⟩ ⟨118,-24⟩ ⟨0,0⟩ 7) (.leaf ⟨8,22⟩ ⟨218,-18⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,19⟩ ⟨218,54⟩ ⟨1,0⟩ 5))
private theorem c_30 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-819200) (425984) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-851968) (425984) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,8⟩ ⟨164,26⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨154,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,4⟩ ⟨168,44⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,7⟩ ⟨162,-20⟩ ⟨1,-2⟩ 5) .skip) (.leaf ⟨3,9⟩ ⟨124,2⟩ ⟨1,0⟩ 2)) (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,1⟩ ⟨156,32⟩ ⟨1,-1⟩ 4)))
private theorem c_32 : checkTwoVarTree true (409600) (892928) (16384) (8192) (-884736) (425984) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,0⟩ ⟨218,72⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨132,4⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,1⟩ ⟨184,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨-2,8⟩ ⟨190,72⟩ ⟨1,-1⟩ 3)))
private theorem c_33 : checkTwoVarTree true (409600) (909312) (16384) (8192) (-884736) (425984) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-884736) (425984) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,8⟩ ⟨200,48⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨0,5⟩ ⟨138,64⟩ ⟨1,0⟩ 4) (.leaf ⟨0,8⟩ ⟨172,64⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨0,4⟩ ⟨164,56⟩ ⟨1,-1⟩ 7) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨208,80⟩ ⟨1,-1⟩ 2))))
private theorem c_35 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-884736) (425984) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-884736) (425984) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX2 (.leaf ⟨-9,44⟩ ⟨144,22⟩ ⟨0,0⟩ 4) (.leaf ⟨6,25⟩ ⟨120,0⟩ ⟨0,0⟩ 3))
private theorem c_37 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-819200) (425984) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-851968) (425984) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_31 t_38
private theorem c_39 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-851968) (425984) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_31 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,14⟩ ⟨158,18⟩ ⟨1,0⟩ 2) (.leaf ⟨4,8⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨6,10⟩ ⟨152,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨9,14⟩ ⟨204,-16⟩ ⟨1,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,-1⟩ 4))
private theorem c_40 : checkTwoVarTree true (475136) (860160) (16384) (8192) (-884736) (409600) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨3,5⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) .skip) (.leaf ⟨2,8⟩ ⟨120,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨136,-8⟩ ⟨1,-1⟩ 3) (.leaf ⟨2,4⟩ ⟨136,-16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨9,14⟩ ⟨208,-10⟩ ⟨1,0⟩ 3))
private theorem c_41 : checkTwoVarTree true (475136) (860160) (16384) (8192) (-884736) (442368) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (475136) (860160) (16384) (8192) (-884736) (425984) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.leaf ⟨3,13⟩ ⟨210,44⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨3,10⟩ ⟨184,10⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨192,32⟩ ⟨1,-1⟩ 3)))
private theorem c_43 : checkTwoVarTree true (475136) (876544) (16384) (8192) (-884736) (425984) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-884736) (425984) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨168,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨188,40⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨3,11⟩ ⟨154,42⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,-1⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6))
private theorem c_45 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-884736) (425984) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-884736) (425984) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨218,74⟩ ⟨1,-1⟩ 3))
private theorem c_47 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-819200) (425984) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-851968) (425984) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,6⟩ ⟨218,90⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨196,-8⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 3)))
private theorem c_49 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-851968) (425984) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-851968) (425984) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_39 t_50
private theorem c_51 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-851968) (425984) (65536) (32768) t_51 = true := combine_splitX2 (by decide) c_39 c_50
private def t_52 : TwoVarTree := .splitY2 t_22 t_51
private theorem c_52 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-851968) (425984) (65536) (32768) t_52 = true := combine_splitY2 (by decide) c_22 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,9⟩ ⟨138,-28⟩ ⟨1,-1⟩ 5))) .skip)))) .skip)
private theorem c_53 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-884736) (491520) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨2,4⟩ ⟨108,0⟩ ⟨1,-1⟩ 4) .skip))))))
private theorem c_54 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-901120) (475136) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨12,37⟩ ⟨216,18⟩ ⟨1,1⟩ 3)))))
private theorem c_55 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-868352) (475136) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨3,10⟩ ⟨114,0⟩ ⟨1,-1⟩ 3) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨120,0⟩ ⟨1,-1⟩ 4) .skip) (.leaf ⟨4,8⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨134,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨5,8⟩ ⟨130,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨1,-1⟩ 4))))
private theorem c_56 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-868352) (475136) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨5,32⟩ ⟨214,54⟩ ⟨1,1⟩ 4) (.splitY2 (.leaf ⟨8,17⟩ ⟨166,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨5,7⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨5,16⟩ ⟨198,22⟩ ⟨1,0⟩ 2)))
private theorem c_57 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-868352) (475136) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-868352) (475136) (16384) (16384) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-868352) (475136) (16384) (16384) t_59 = true := combine_splitY2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitX3 t_54 t_59
private theorem c_60 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-884736) (475136) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_54 c_59
private def t_61 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,5⟩ ⟨148,0⟩ ⟨1,-1⟩ 3)))) .skip) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,7⟩ ⟨114,0⟩ ⟨1,-1⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨2,11⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨3,5⟩ ⟨146,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨4,5⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨4,15⟩ ⟨186,-6⟩ ⟨1,0⟩ 2)))))))
private theorem c_61 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-884736) (507904) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-884736) (491520) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_53 t_62
private theorem c_63 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-884736) (491520) (32768) (32768) t_63 = true := combine_splitX2 (by decide) c_53 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨142,-16⟩ ⟨1,-2⟩ 4)))) .skip)) (.splitX2 (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨1,-1⟩ 3))) .skip) (.leaf ⟨1,9⟩ ⟨146,6⟩ ⟨1,0⟩ 7)) (.splitY2 (.splitX2 (.leaf ⟨3,7⟩ ⟨124,4⟩ ⟨1,0⟩ 3) (.leaf ⟨-1,17⟩ ⟨198,78⟩ ⟨1,1⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨162,2⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨184,0⟩ ⟨1,-2⟩ 3)))))
private theorem c_64 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-901120) (475136) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨2,3⟩ ⟨164,-24⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,-2⟩ 4)))) (.splitY2 (.splitX2 (.leaf ⟨1,12⟩ ⟨132,22⟩ ⟨1,0⟩ 3) (.splitY2 (.leaf ⟨5,13⟩ ⟨146,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨7,60⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,7⟩ ⟨136,64⟩ ⟨1,0⟩ 5)))
private theorem c_65 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-868352) (475136) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,12⟩ ⟨164,32⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨186,40⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,4⟩ ⟨182,72⟩ ⟨1,-1⟩ 3)))
private theorem c_66 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-868352) (475136) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-868352) (475136) (16384) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-884736) (475136) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨162,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨154,8⟩ ⟨1,-2⟩ 4)))))
private theorem c_69 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-901120) (507904) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-2⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨2,3⟩ ⟨186,4⟩ ⟨1,-1⟩ 2)) .skip) (.leaf ⟨1,9⟩ ⟨148,34⟩ ⟨1,0⟩ 2)))))
private theorem c_70 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-868352) (507904) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨2,6⟩ ⟨186,-8⟩ ⟨1,-2⟩ 4) .skip) (.leaf ⟨-5,21⟩ ⟨176,40⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨-5,22⟩ ⟨184,48⟩ ⟨1,0⟩ 2) (.leaf ⟨-2,10⟩ ⟨33,7⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,1⟩ ⟨158,38⟩ ⟨1,-2⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨150,12⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨158,16⟩ ⟨1,-2⟩ 4)) (.leaf ⟨0,3⟩ ⟨216,24⟩ ⟨1,-1⟩ 3)))
private theorem c_71 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-868352) (507904) (16384) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-868352) (507904) (16384) (16384) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitX3 t_69 t_72
private theorem c_73 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-884736) (507904) (32768) (16384) t_73 = true := combine_splitX3 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitY3 t_68 t_73
private theorem c_74 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-884736) (491520) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_68 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨126,0⟩ ⟨1,-1⟩ 3))) .skip) (.leaf ⟨1,13⟩ ⟨170,44⟩ ⟨1,0⟩ 5)) (.leaf ⟨4,11⟩ ⟨116,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-3,13⟩ ⟨160,52⟩ ⟨1,0⟩ 4))) .skip) (.splitY2 (.splitX2 (.leaf ⟨3,11⟩ ⟨114,4⟩ ⟨1,0⟩ 2) (.leaf ⟨5,10⟩ ⟨154,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨-3,14⟩ ⟨176,50⟩ ⟨1,0⟩ 4))))
private theorem c_75 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-884736) (491520) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,5⟩ ⟨112,-4⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨3,13⟩ ⟨178,10⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨148,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨2,13⟩ ⟨190,32⟩ ⟨1,0⟩ 4)))
private theorem c_76 : checkTwoVarTree true (507904) (860160) (16384) (8192) (-884736) (491520) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,8⟩ ⟨188,48⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨-1,7⟩ ⟨168,48⟩ ⟨1,0⟩ 6) (.leaf ⟨2,3⟩ ⟨184,32⟩ ⟨1,-1⟩ 3)))
private theorem c_77 : checkTwoVarTree true (507904) (876544) (16384) (8192) (-884736) (491520) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-884736) (491520) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-884736) (491520) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-3,14⟩ ⟨168,52⟩ ⟨1,0⟩ 2) (.leaf ⟨0,1⟩ ⟨154,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨0,2⟩ ⟨178,62⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,5⟩ ⟨134,4⟩ ⟨1,-1⟩ 5)) (.leaf ⟨3,7⟩ ⟨200,40⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨4,9⟩ ⟨218,18⟩ ⟨1,0⟩ 4) (.leaf ⟨0,4⟩ ⟨178,64⟩ ⟨1,-1⟩ 6)))
private theorem c_80 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-884736) (491520) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-884736) (491520) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_74 t_81
private theorem c_82 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-884736) (491520) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_74 c_81
private def t_83 : TwoVarTree := .splitY2 t_63 t_82
private theorem c_83 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-884736) (491520) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_63 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨16,125⟩ ⟨144,-4⟩ ⟨0,0⟩ 7))) (.splitY2 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,59⟩ ⟨184,8⟩ ⟨1,1⟩ 3))) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 2))))
private theorem c_84 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-819200) (475136) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨6,39⟩ ⟨56,-6⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-5,46⟩ ⟨76,2⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,82⟩ ⟨148,12⟩ ⟨0,0⟩ 3)))
private theorem c_85 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-819200) (475136) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-12,83⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,10⟩ ⟨142,-16⟩ ⟨1,-1⟩ 6)) (.leaf ⟨0,19⟩ ⟨32,3⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨8,19⟩ ⟨160,-20⟩ ⟨1,0⟩ 5) (.leaf ⟨2,5⟩ ⟨214,32⟩ ⟨1,-1⟩ 3)))
private theorem c_86 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-819200) (475136) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-819200) (475136) (32768) (16384) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-819200) (475136) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨4,24⟩ ⟨146,-22⟩ ⟨1,0⟩ 3)) (.leaf ⟨-2,25⟩ ⟨160,20⟩ ⟨1,0⟩ 3)))))
private theorem c_89 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-835584) (507904) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,47⟩ ⟨160,20⟩ ⟨1,0⟩ 4) (.leaf ⟨48,-7⟩ ⟨-9,-72⟩ ⟨0,0⟩ 5)))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-7,123⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,21⟩ ⟨182,22⟩ ⟨2,-1⟩ 2)) (.leaf ⟨-3,89⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨15,88⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,31⟩ ⟨64,-8⟩ ⟨0,0⟩ 6))))
private theorem c_90 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-802816) (507904) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-819200) (507904) (32768) (16384) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY3 t_88 t_91
private theorem c_92 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-819200) (491520) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨14,119⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,62⟩ ⟨216,48⟩ ⟨1,1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-3,54⟩ ⟨192,36⟩ ⟨1,1⟩ 3) (.leaf ⟨3,12⟩ ⟨122,0⟩ ⟨1,-1⟩ 6)) (.leaf ⟨5,84⟩ ⟨136,-4⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)))
private theorem c_93 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-819200) (475136) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨120,0⟩ ⟨1,-1⟩ 3)))) .skip) (.splitY2 (.splitX2 (.leaf ⟨48,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 8) (.leaf ⟨10,33⟩ ⟨160,-12⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,88⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_94 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-819200) (507904) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-819200) (491520) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨32,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨6,28⟩ ⟨176,14⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,12⟩ ⟨140,-32⟩ ⟨1,-1⟩ 4))) (.leaf ⟨22,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_96 : checkTwoVarTree true (507904) (794624) (16384) (8192) (-819200) (491520) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.leaf ⟨6,27⟩ ⟨154,8⟩ ⟨1,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,14⟩ ⟨122,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨6,10⟩ ⟨126,-2⟩ ⟨1,-1⟩ 3)) (.leaf ⟨6,11⟩ ⟨132,0⟩ ⟨1,-1⟩ 8)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)))
private theorem c_97 : checkTwoVarTree true (507904) (811008) (16384) (8192) (-819200) (491520) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-819200) (491520) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX2 t_95 t_98
private theorem c_99 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-819200) (491520) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_95 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨146,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,21⟩ ⟨178,36⟩ ⟨1,0⟩ 2)) (.leaf ⟨2,13⟩ ⟨188,40⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,8⟩ ⟨132,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,17⟩ ⟨148,28⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,14⟩ ⟨176,24⟩ ⟨1,-1⟩ 6)))
private theorem c_100 : checkTwoVarTree true (475136) (827392) (16384) (8192) (-819200) (491520) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.leaf ⟨17,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨4,7⟩ ⟨130,4⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 7)) (.leaf ⟨7,13⟩ ⟨218,6⟩ ⟨1,-1⟩ 3)))
private theorem c_101 : checkTwoVarTree true (475136) (843776) (16384) (8192) (-819200) (491520) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-819200) (491520) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,18⟩ ⟨168,-8⟩ ⟨1,0⟩ 2) (.leaf ⟨10,61⟩ ⟨144,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,61⟩ ⟨144,24⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,9⟩ ⟨214,44⟩ ⟨1,-1⟩ 3))) (.leaf ⟨4,17⟩ ⟨216,54⟩ ⟨1,0⟩ 5))
private theorem c_103 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-819200) (491520) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-819200) (491520) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY2 t_99 t_104
private theorem c_105 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-819200) (491520) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .splitX2 t_92 t_105
private theorem c_106 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-819200) (491520) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_92 c_105
private def t_107 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-8,19⟩ ⟨152,60⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨166,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨3,9⟩ ⟨218,18⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-8,24⟩ ⟨144,48⟩ ⟨1,0⟩ 5) (.leaf ⟨-3,22⟩ ⟨156,22⟩ ⟨1,0⟩ 3)) (.leaf ⟨-1,16⟩ ⟨32,0⟩ ⟨0,0⟩ 4)))
private theorem c_107 : checkTwoVarTree true (409600) (860160) (16384) (8192) (-819200) (491520) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,17⟩ ⟨122,-52⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨106,-16⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨140,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨178,16⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,1⟩ ⟨162,20⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,5⟩ ⟨15,-1⟩ ⟨0,0⟩ 3)))
private theorem c_108 : checkTwoVarTree true (409600) (876544) (16384) (8192) (-819200) (491520) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-819200) (491520) (32768) (32768) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,32⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,15⟩ ⟨182,30⟩ ⟨2,-1⟩ 2) (.leaf ⟨4,14⟩ ⟨170,36⟩ ⟨2,-1⟩ 2)) (.leaf ⟨4,31⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,8⟩ ⟨194,64⟩ ⟨1,-1⟩ 3))) (.leaf ⟨2,15⟩ ⟨200,28⟩ ⟨1,0⟩ 6))
private theorem c_110 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-819200) (491520) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-819200) (491520) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,41⟩ ⟨134,-6⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,2⟩ ⟨194,40⟩ ⟨1,-2⟩ 6) (.leaf ⟨2,4⟩ ⟨180,-68⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,10⟩ ⟨214,50⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,4⟩ ⟨196,80⟩ ⟨1,-1⟩ 5) (.leaf ⟨3,12⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_112 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-819200) (491520) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,15⟩ ⟨196,64⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨3,15⟩ ⟨218,74⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨2,10⟩ ⟨218,90⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨154,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨218,74⟩ ⟨1,-1⟩ 2)))
private theorem c_114 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-819200) (491520) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-819200) (491520) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY2 t_106 t_115
private theorem c_116 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-819200) (491520) (32768) (32768) t_116 = true := combine_splitY2 (by decide) c_106 c_115
private def t_117 : TwoVarTree := .splitX3 t_83 t_116
private theorem c_117 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-851968) (491520) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_83 c_116
private def t_118 : TwoVarTree := .splitY3 t_52 t_117
private theorem c_118 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) t_118 = true := combine_splitY3 (by decide) c_52 c_117

def s3_tree_214 : TwoVarTree := t_118
theorem s3_cert_214 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-851968) (458752) (65536) (65536) s3_tree_214 = true := c_118

end DualSmale
