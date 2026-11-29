import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨13,-127⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨4,11⟩ ⟨106,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,7⟩ ⟨176,-24⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 3))
private theorem c_0 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-196608) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,6⟩ ⟨188,-12⟩ ⟨-1,-7⟩ 5) (.leaf ⟨4,11⟩ ⟨158,-16⟩ ⟨-1,-3⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨142,-24⟩ ⟨-1,-4⟩ 3) (.leaf ⟨5,22⟩ ⟨128,-16⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨144,-16⟩ ⟨-1,-4⟩ 6)))))
private theorem c_1 : checkTwoVarTree true (409600) (794624) (16384) (8192) (-229376) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨96,-8⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨-1,-7⟩ 7)) (.splitY2 (.leaf ⟨0,0⟩ ⟨154,-16⟩ ⟨-1,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨122,-22⟩ ⟨-2,-3⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,6⟩ ⟨68,-14⟩ ⟨0,-3⟩ 2) .skip) (.leaf ⟨2,4⟩ ⟨186,4⟩ ⟨-1,-9⟩ 4)) (.leaf ⟨5,23⟩ ⟨128,0⟩ ⟨0,0⟩ 7))))
private theorem c_2 : checkTwoVarTree true (409600) (811008) (16384) (8192) (-229376) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-229376) (884736) (32768) (32768) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨7,23⟩ ⟨176,-16⟩ ⟨0,0⟩ 3))
private theorem c_4 : checkTwoVarTree true (442368) (794624) (16384) (8192) (-229376) (868352) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨152,-12⟩ ⟨-1,-3⟩ 4)) (.splitY2 (.leaf ⟨2,4⟩ ⟨162,12⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨128,-10⟩ ⟨-1,-3⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨6,13⟩ ⟨142,-8⟩ ⟨1,-5⟩ 5) (.leaf ⟨0,0⟩ ⟨118,-4⟩ ⟨-1,-4⟩ 3)) (.splitY2 (.leaf ⟨5,11⟩ ⟨156,-16⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨27,0⟩ ⟨0,-1⟩ 3))))
private theorem c_5 : checkTwoVarTree true (442368) (794624) (16384) (8192) (-229376) (901120) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (442368) (794624) (16384) (8192) (-229376) (884736) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨3,11⟩ ⟨116,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨142,-16⟩ ⟨-1,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨-1,-4⟩ 3) (.leaf ⟨3,11⟩ ⟨172,-16⟩ ⟨1,-5⟩ 3))))
private theorem c_7 : checkTwoVarTree true (442368) (811008) (16384) (8192) (-229376) (884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-229376) (884736) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-229376) (884736) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,23⟩ ⟨152,-2⟩ ⟨0,0⟩ 6) (.leaf ⟨8,23⟩ ⟨180,-24⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨4,12⟩ ⟨160,-16⟩ ⟨-1,-5⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨164,-16⟩ ⟨-1,-5⟩ 3) .skip) (.leaf ⟨4,11⟩ ⟨152,-16⟩ ⟨-1,-5⟩ 4))) (.splitX2 (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨64,-2⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨3,11⟩ ⟨60,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨72,-8⟩ ⟨0,0⟩ 3)))))
private theorem c_10 : checkTwoVarTree true (409600) (794624) (16384) (8192) (-163840) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨124,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨4,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨2,4⟩ ⟨142,2⟩ ⟨-1,-5⟩ 4)) (.splitX2 (.leaf ⟨5,16⟩ ⟨168,-4⟩ ⟨1,-6⟩ 8) (.leaf ⟨3,11⟩ ⟨104,0⟩ ⟨0,0⟩ 3))))
private theorem c_11 : checkTwoVarTree true (409600) (811008) (16384) (8192) (-163840) (884736) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-163840) (884736) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨118,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨152,-16⟩ ⟨-2,-5⟩ 3)) (.leaf ⟨2,4⟩ ⟨146,10⟩ ⟨0,-5⟩ 3)) (.splitX2 (.leaf ⟨7,22⟩ ⟨152,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨94,0⟩ ⟨0,0⟩ 3))))
private theorem c_13 : checkTwoVarTree true (442368) (794624) (16384) (8192) (-163840) (884736) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨5,7⟩ ⟨200,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨180,0⟩ ⟨1,-6⟩ 3) (.leaf ⟨4,11⟩ ⟨124,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨138,-8⟩ ⟨0,0⟩ 4)))
private theorem c_14 : checkTwoVarTree true (442368) (811008) (16384) (8192) (-163840) (884736) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-163840) (884736) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-163840) (884736) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitX3 t_9 t_16
private theorem c_17 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-196608) (884736) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitY3 t_0 t_17
private theorem c_18 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-196608) (851968) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_0 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,5⟩ ⟨136,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,6⟩ ⟨192,-68⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 2))
private theorem c_19 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-196608) (819200) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨126,-2⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨120,16⟩ ⟨0,-5⟩ 5) (.leaf ⟨4,9⟩ ⟨184,-30⟩ ⟨0,-6⟩ 3)) (.splitX2 (.leaf ⟨3,11⟩ ⟨186,-16⟩ ⟨0,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨80,8⟩ ⟨0,-3⟩ 3))))
private theorem c_20 : checkTwoVarTree true (409600) (827392) (16384) (8192) (-229376) (884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.leaf ⟨1,2⟩ ⟨48,-6⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨134,8⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨1,3⟩ ⟨42,-2⟩ ⟨0,0⟩ 4)))
private theorem c_21 : checkTwoVarTree true (409600) (843776) (16384) (8192) (-229376) (884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-229376) (884736) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,8⟩ ⟨184,-24⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨3,11⟩ ⟨184,-16⟩ ⟨1,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨144,32⟩ ⟨1,-4⟩ 4))) (.leaf ⟨1,3⟩ ⟨44,-8⟩ ⟨0,0⟩ 6))
private theorem c_23 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-229376) (884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-229376) (884736) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨53,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨82,15⟩ ⟨0,-2⟩ 3) (.leaf ⟨4,11⟩ ⟨132,-12⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,11⟩ ⟨144,-16⟩ ⟨0,0⟩ 4))) (.leaf ⟨2,6⟩ ⟨94,-15⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨5,11⟩ ⟨178,-32⟩ ⟨0,0⟩ 6) (.leaf ⟨3,4⟩ ⟨200,-56⟩ ⟨0,0⟩ 3)))
private theorem c_25 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-163840) (884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-196608) (884736) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY3 t_19 t_26
private theorem c_27 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-196608) (851968) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_19 c_26
private def t_28 : TwoVarTree := .splitY2 t_18 t_27
private theorem c_28 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-196608) (851968) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_18 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,10⟩ ⟨184,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨2,3⟩ ⟨50,-4⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,12⟩ ⟨176,-8⟩ ⟨0,0⟩ 3))
private theorem c_29 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-196608) (819200) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨110,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨38,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨5,7⟩ ⟨192,-40⟩ ⟨0,-4⟩ 3)) (.splitX2 (.leaf ⟨6,9⟩ ⟨174,-30⟩ ⟨0,-4⟩ 3) (.leaf ⟨5,7⟩ ⟨196,-44⟩ ⟨0,-5⟩ 2)))) (.splitY3 (.leaf ⟨4,11⟩ ⟨212,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨2,3⟩ ⟨184,-32⟩ ⟨0,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨50,-4⟩ ⟨0,-1⟩ 4))))
private theorem c_30 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-229376) (884736) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,7⟩ ⟨192,-12⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨100,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨44,-13⟩ ⟨0,-1⟩ 3))) (.leaf ⟨5,11⟩ ⟨166,-26⟩ ⟨0,0⟩ 4))
private theorem c_31 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-229376) (884736) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-229376) (884736) (32768) (32768) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,7⟩ ⟨184,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨4,11⟩ ⟨104,-8⟩ ⟨0,0⟩ 7) (.leaf ⟨5,11⟩ ⟨136,-8⟩ ⟨0,0⟩ 4))) (.leaf ⟨4,11⟩ ⟨160,-8⟩ ⟨0,0⟩ 5)) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 8))
private theorem c_33 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-163840) (884736) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-196608) (884736) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_29 t_34
private theorem c_35 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-196608) (851968) (65536) (65536) t_35 = true := combine_splitY3 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,7⟩ ⟨200,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨7,9⟩ ⟨200,-16⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,6⟩ ⟨87,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,5⟩ ⟨184,84⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 4) (.leaf ⟨3,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2))))
private theorem c_36 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-196608) (851968) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-196608) (851968) (65536) (65536) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_28 t_37
private theorem c_38 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-196608) (851968) (65536) (65536) t_38 = true := combine_splitX2 (by decide) c_28 c_37
private def t_39 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 1))
private theorem c_39 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-65536) (819200) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨116,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,22⟩ ⟨120,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨5,23⟩ ⟨148,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨76,-6⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨5,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨6,23⟩ ⟨184,-16⟩ ⟨0,0⟩ 4))))
private theorem c_40 : checkTwoVarTree true (409600) (794624) (16384) (8192) (-98304) (884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨4,9⟩ ⟨192,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨100,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨120,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨144,-12⟩ ⟨0,0⟩ 2))))
private theorem c_41 : checkTwoVarTree true (409600) (811008) (16384) (8192) (-98304) (884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-98304) (884736) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,11⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨88,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨108,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨136,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨5,8⟩ ⟨192,-36⟩ ⟨0,0⟩ 2) (.leaf ⟨4,11⟩ ⟨204,0⟩ ⟨0,0⟩ 5)))
private theorem c_43 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-98304) (884736) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-98304) (884736) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨5,23⟩ ⟨180,0⟩ ⟨0,0⟩ 6) (.leaf ⟨3,11⟩ ⟨104,-4⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨96,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨120,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨3,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨4,11⟩ ⟨152,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨4,11⟩ ⟨184,0⟩ ⟨0,0⟩ 4))))
private theorem c_45 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-32768) (884736) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨4,11⟩ ⟨144,0⟩ ⟨0,0⟩ 5) (.leaf ⟨4,11⟩ ⟨176,16⟩ ⟨0,0⟩ 4))) (.leaf ⟨5,7⟩ ⟨200,-8⟩ ⟨0,0⟩ 5))
private theorem c_46 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-32768) (884736) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-32768) (884736) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX3 t_44 t_47
private theorem c_48 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-65536) (884736) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitY3 t_39 t_48
private theorem c_49 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-65536) (851968) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_39 c_48
private def t_50 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,2⟩ ⟨92,-20⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,15⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨50,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,7⟩ ⟨176,84⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,7⟩ ⟨176,72⟩ ⟨0,0⟩ 3))))
private theorem c_50 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-65536) (851968) (65536) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-65536) (851968) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨5,6⟩ ⟨176,-24⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,4⟩ ⟨100,-16⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨5,11⟩ ⟨184,16⟩ ⟨0,0⟩ 3) (.leaf ⟨7,8⟩ ⟨200,-24⟩ ⟨0,0⟩ 2)) (.leaf ⟨4,5⟩ ⟨100,-8⟩ ⟨0,0⟩ 3))))
private theorem c_52 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-65536) (851968) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,5⟩ ⟨192,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨6,5⟩ ⟨200,-56⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,5⟩ ⟨192,-36⟩ ⟨0,0⟩ 2) (.leaf ⟨4,5⟩ ⟨184,-40⟩ ⟨0,0⟩ 2))))
private theorem c_53 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-65536) (851968) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-65536) (851968) (65536) (65536) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-65536) (851968) (65536) (65536) t_55 = true := combine_splitX2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitX3 t_38 t_55
private theorem c_56 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-131072) (851968) (131072) (65536) t_56 = true := combine_splitX3 (by decide) c_38 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨136,-28⟩ ⟨0,0⟩ 3) (.leaf ⟨3,5⟩ ⟨144,-8⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,12⟩ ⟨188,-20⟩ ⟨0,0⟩ 5) (.leaf ⟨3,4⟩ ⟨212,-56⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨53,-18⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,3⟩ ⟨200,84⟩ ⟨0,0⟩ 5) (.leaf ⟨1,3⟩ ⟨192,84⟩ ⟨0,0⟩ 3))))
private theorem c_57 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-196608) (851968) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨1,1⟩ ⟨140,-28⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,3⟩ ⟨200,84⟩ ⟨0,0⟩ 3)))
private theorem c_58 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-196608) (851968) (65536) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-196608) (851968) (65536) (65536) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,5⟩ ⟨200,-48⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,2⟩ ⟨200,-52⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 2))))
private theorem c_60 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-196608) (851968) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-196608) (851968) (65536) (65536) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨200,-28⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨-1,3⟩ ⟨176,84⟩ ⟨0,0⟩ 3) (.leaf ⟨1,3⟩ ⟨184,84⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨-1,5⟩ ⟨176,84⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,7⟩ ⟨176,84⟩ ⟨0,0⟩ 2)))) (.splitY3 (.leaf ⟨3,5⟩ ⟨148,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,3⟩ ⟨200,84⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨4,-3⟩ 3))))
private theorem c_62 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-65536) (851968) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,13⟩ ⟨200,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2))) (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 4))
private theorem c_63 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-65536) (851968) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-65536) (851968) (65536) (65536) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX3 t_61 t_64
private theorem c_65 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-131072) (851968) (131072) (65536) t_65 = true := combine_splitX3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitY2 t_56 t_65
private theorem c_66 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-131072) (851968) (131072) (65536) t_66 = true := combine_splitY2 (by decide) c_56 c_65

def s3_tree_295 : TwoVarTree := t_66
theorem s3_cert_295 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-131072) (851968) (131072) (65536) s3_tree_295 = true := c_66

end DualSmale
