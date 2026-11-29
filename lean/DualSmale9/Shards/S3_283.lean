import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,10⟩ ⟨214,40⟩ ⟨1,-4⟩ 2)) .skip)) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,17⟩ ⟨218,4⟩ ⟨3,-4⟩ 3) (.leaf ⟨3,9⟩ ⟨154,-24⟩ ⟨1,-3⟩ 2))) (.splitY2 (.leaf ⟨5,14⟩ ⟨154,-18⟩ ⟨2,-3⟩ 4) (.splitX2 (.leaf ⟨2,6⟩ ⟨212,20⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,6⟩ ⟨154,8⟩ ⟨1,-2⟩ 2)))))
private theorem c_0 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-491520) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,17⟩ ⟨218,38⟩ ⟨4,-4⟩ 4) (.splitX2 (.leaf ⟨1,9⟩ ⟨202,24⟩ ⟨2,-3⟩ 3) (.leaf ⟨3,7⟩ ⟨218,0⟩ ⟨1,-4⟩ 2))) (.splitX3 (.leaf ⟨2,9⟩ ⟨218,38⟩ ⟨3,-4⟩ 3) (.leaf ⟨1,3⟩ ⟨212,16⟩ ⟨1,-3⟩ 3)))
private theorem c_1 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-491520) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,6⟩ ⟨218,-32⟩ ⟨0,-4⟩ 2) (.leaf ⟨5,6⟩ ⟨218,-52⟩ ⟨1,-3⟩ 2)) (.leaf ⟨2,3⟩ ⟨212,-28⟩ ⟨0,-3⟩ 2)) (.splitX3 (.leaf ⟨4,5⟩ ⟨218,-60⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨120,-12⟩ ⟨0,-1⟩ 3)))
private theorem c_2 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-491520) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-491520) (802816) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-491520) (802816) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨218,18⟩ ⟨2,-3⟩ 3)) .skip))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨202,0⟩ ⟨0,-4⟩ 3)) .skip)) (.splitX2 (.splitY2 .skip (.leaf ⟨1,7⟩ ⟨218,8⟩ ⟨2,-5⟩ 3)) (.splitY2 (.leaf ⟨2,5⟩ ⟨218,12⟩ ⟨0,-4⟩ 5) (.leaf ⟨1,3⟩ ⟨214,4⟩ ⟨1,-3⟩ 3)))))
private theorem c_5 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-491520) (835584) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-491520) (819200) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨4,20⟩ ⟨218,8⟩ ⟨3,-4⟩ 2) (.leaf ⟨2,9⟩ ⟨218,74⟩ ⟨0,-4⟩ 3)) (.leaf ⟨4,10⟩ ⟨212,4⟩ ⟨1,-3⟩ 3)) (.leaf ⟨3,6⟩ ⟨212,0⟩ ⟨0,-3⟩ 4)) (.splitY2 (.leaf ⟨5,11⟩ ⟨218,8⟩ ⟨1,-3⟩ 2) (.leaf ⟨1,2⟩ ⟨144,0⟩ ⟨0,-1⟩ 6)))
private theorem c_7 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-491520) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨218,50⟩ ⟨0,-5⟩ 3)) .skip) (.splitY2 (.splitY3 (.leaf ⟨3,9⟩ ⟨218,36⟩ ⟨1,-4⟩ 2) .skip) (.leaf ⟨1,11⟩ ⟨218,14⟩ ⟨1,-3⟩ 3))) (.splitX2 (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨2,8⟩ ⟨218,56⟩ ⟨1,-3⟩ 2)) .skip) (.splitX2 (.leaf ⟨2,5⟩ ⟨212,20⟩ ⟨0,-3⟩ 4) (.leaf ⟨1,8⟩ ⟨218,74⟩ ⟨3,-2⟩ 3))) (.leaf ⟨1,7⟩ ⟨154,22⟩ ⟨1,-2⟩ 7)))
private theorem c_8 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-491520) (835584) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-491520) (819200) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,5⟩ ⟨214,32⟩ ⟨0,-2⟩ 4) (.splitX3 (.leaf ⟨7,13⟩ ⟨218,-32⟩ ⟨3,-5⟩ 4) (.leaf ⟨3,2⟩ ⟨152,-26⟩ ⟨0,-2⟩ 3))) (.leaf ⟨1,4⟩ ⟨154,18⟩ ⟨1,-2⟩ 5)) (.splitY2 (.leaf ⟨2,7⟩ ⟨218,64⟩ ⟨1,-3⟩ 3) (.leaf ⟨4,5⟩ ⟨218,-56⟩ ⟨1,-2⟩ 4)))
private theorem c_10 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-491520) (819200) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-491520) (819200) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-491520) (819200) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨6,16⟩ ⟨218,-28⟩ ⟨1,-5⟩ 8) (.leaf ⟨3,13⟩ ⟨218,22⟩ ⟨2,-5⟩ 3)) (.leaf ⟨5,9⟩ ⟨216,-30⟩ ⟨0,-5⟩ 6)) (.splitY2 (.splitX3 (.leaf ⟨11,29⟩ ⟨218,-14⟩ ⟨4,-6⟩ 3) (.leaf ⟨11,39⟩ ⟨144,-24⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨2,7⟩ ⟨168,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨92,-16⟩ ⟨0,-1⟩ 3))))
private theorem c_13 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-425984) (802816) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨2,6⟩ ⟨154,10⟩ ⟨1,-4⟩ 3)) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨106,4⟩ ⟨0,-2⟩ 2)) .skip) (.splitX2 (.leaf ⟨3,23⟩ ⟨218,-16⟩ ⟨4,-5⟩ 3) (.leaf ⟨3,6⟩ ⟨218,4⟩ ⟨0,-4⟩ 2))))
private theorem c_14 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-442368) (835584) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨4,7⟩ ⟨212,-30⟩ ⟨0,-5⟩ 5)) (.splitX2 (.leaf ⟨3,5⟩ ⟨212,-4⟩ ⟨1,-5⟩ 4) (.leaf ⟨5,9⟩ ⟨212,6⟩ ⟨3,-5⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨4,7⟩ ⟨212,-20⟩ ⟨0,-5⟩ 3) (.leaf ⟨4,7⟩ ⟨176,-24⟩ ⟨0,-4⟩ 2)) (.splitX2 (.leaf ⟨2,3⟩ ⟨154,-40⟩ ⟨0,-3⟩ 2) (.leaf ⟨2,7⟩ ⟨204,-8⟩ ⟨1,-3⟩ 2))))
private theorem c_15 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-409600) (835584) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-425984) (835584) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-425984) (819200) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,10⟩ ⟨214,-60⟩ ⟨1,-5⟩ 6) (.splitX3 (.leaf ⟨2,4⟩ ⟨154,0⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,3⟩ ⟨96,8⟩ ⟨1,-2⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨78,-16⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,3⟩ ⟨154,8⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨54,-14⟩ ⟨0,-1⟩ 6))))
private theorem c_18 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-425984) (819200) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-76⟩ ⟨-1,-1⟩ 4) (.splitX3 (.leaf ⟨3,3⟩ ⟨214,-34⟩ ⟨0,-3⟩ 8) (.leaf ⟨0,0⟩ ⟨68,-18⟩ ⟨0,-1⟩ 8))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨80,-18⟩ ⟨0,-1⟩ 6)))
private theorem c_19 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-425984) (819200) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-425984) (819200) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-425984) (819200) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,7⟩ ⟨154,-4⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨2,6⟩ ⟨154,32⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,5⟩ ⟨148,4⟩ ⟨1,-2⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,-20⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,7⟩ ⟨212,16⟩ ⟨1,-3⟩ 6))) (.splitY2 (.leaf ⟨3,12⟩ ⟨218,8⟩ ⟨1,-3⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,7⟩ ⟨218,-6⟩ ⟨1,-3⟩ 2))))
private theorem c_22 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-425984) (819200) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨5,3⟩ ⟨212,-72⟩ ⟨0,-3⟩ 2) (.leaf ⟨2,3⟩ ⟨172,-22⟩ ⟨1,-2⟩ 2))) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5))
private theorem c_23 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-425984) (819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-425984) (819200) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_21 t_24
private theorem c_25 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-425984) (819200) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitX3 t_12 t_25
private theorem c_26 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-458752) (819200) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_12 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,5⟩ ⟨212,-32⟩ ⟨1,-3⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨98,-4⟩ ⟨0,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨154,12⟩ ⟨1,-3⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨116,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,5⟩ ⟨218,16⟩ ⟨2,-5⟩ 3))) (.splitY2 (.leaf ⟨2,5⟩ ⟨218,32⟩ ⟨1,-4⟩ 3) (.leaf ⟨1,3⟩ ⟨218,32⟩ ⟨1,-3⟩ 3)))
private theorem c_27 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-491520) (819200) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨116,-16⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨1,3⟩ ⟨126,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨72,-16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨78,-16⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨120,-40⟩ ⟨0,-1⟩ 3)))
private theorem c_28 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-425984) (819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-458752) (819200) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨212,-8⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨80,-32⟩ ⟨0,-1⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,-32⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨120,-64⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-84⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-24⟩ ⟨1,-2⟩ 3)))
private theorem c_30 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-458752) (819200) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-458752) (819200) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨146,34⟩ ⟨1,-2⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨184,-48⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-72⟩ ⟨0,-1⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-72⟩ ⟨0,-1⟩ 4) (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨1,-1⟩ 2)) (.leaf ⟨2,1⟩ ⟨212,-76⟩ ⟨0,0⟩ 4)))
private theorem c_32 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-458752) (819200) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-458752) (819200) (65536) (32768) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_26 t_33
private theorem c_34 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-458752) (819200) (65536) (32768) t_34 = true := combine_splitY2 (by decide) c_26 c_33
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨154,20⟩ ⟨2,-3⟩ 3)) .skip)))) .skip)
private theorem c_35 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-491520) (884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨212,40⟩ ⟨1,-3⟩ 3)) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨218,16⟩ ⟨1,-3⟩ 3) .skip) (.leaf ⟨2,3⟩ ⟨188,-24⟩ ⟨1,-2⟩ 8)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨216,14⟩ ⟨1,-3⟩ 3)) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,6⟩ ⟨218,-14⟩ ⟨1,-4⟩ 3) .skip) (.leaf ⟨1,2⟩ ⟨218,8⟩ ⟨0,-4⟩ 7)) (.leaf ⟨2,3⟩ ⟨218,0⟩ ⟨1,-3⟩ 6)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨216,16⟩ ⟨2,-3⟩ 3)) .skip)))))
private theorem c_36 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-491520) (884736) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-491520) (884736) (32768) (32768) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨216,6⟩ ⟨2,-4⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨-1,5⟩ ⟨218,58⟩ ⟨4,-4⟩ 5)) (.splitY2 (.leaf ⟨2,3⟩ ⟨216,16⟩ ⟨1,-4⟩ 3) (.leaf ⟨1,1⟩ ⟨214,-8⟩ ⟨1,-3⟩ 4))))
private theorem c_38 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-491520) (868352) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,3⟩ ⟨216,-26⟩ ⟨1,-4⟩ 4) (.leaf ⟨1,3⟩ ⟨218,30⟩ ⟨3,-4⟩ 3)) (.leaf ⟨0,2⟩ ⟨170,-2⟩ ⟨-1,-2⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨87,-6⟩ ⟨0,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨200,-48⟩ ⟨1,-3⟩ 3)))
private theorem c_39 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-491520) (868352) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-491520) (868352) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨206,36⟩ ⟨4,-3⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨214,40⟩ ⟨2,-3⟩ 5)) .skip)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨212,-36⟩ ⟨0,-4⟩ 3) .skip) (.leaf ⟨2,2⟩ ⟨212,-90⟩ ⟨-1,-4⟩ 4)) (.leaf ⟨1,2⟩ ⟨212,12⟩ ⟨2,-4⟩ 6))))
private theorem c_41 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-491520) (901120) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-491520) (884736) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨2,3⟩ ⟨218,40⟩ ⟨1,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨214,-6⟩ ⟨0,-3⟩ 3)) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨148,16⟩ ⟨1,-2⟩ 3)) .skip) (.splitY2 (.splitY3 (.leaf ⟨2,3⟩ ⟨214,-8⟩ ⟨1,-3⟩ 4) .skip) (.leaf ⟨1,3⟩ ⟨214,12⟩ ⟨2,-3⟩ 4))))
private theorem c_43 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-491520) (884736) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨154,20⟩ ⟨1,-2⟩ 2) (.splitX3 (.leaf ⟨4,7⟩ ⟨218,-30⟩ ⟨3,-5⟩ 3) (.leaf ⟨2,2⟩ ⟨214,0⟩ ⟨0,-3⟩ 3))) (.splitY3 (.leaf ⟨1,1⟩ ⟨204,-48⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,3⟩ ⟨178,12⟩ ⟨2,-2⟩ 4)))
private theorem c_44 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-491520) (884736) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-491520) (884736) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨154,-22⟩ ⟨0,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨214,16⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨176,-48⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨69,4⟩ ⟨0,-1⟩ 2)))
private theorem c_46 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-491520) (884736) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-491520) (884736) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_42 t_47
private theorem c_48 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-491520) (884736) (32768) (32768) t_48 = true := combine_splitX2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := .splitY2 t_37 t_48
private theorem c_49 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-491520) (884736) (32768) (32768) t_49 = true := combine_splitY2 (by decide) c_37 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨218,4⟩ ⟨2,-5⟩ 5)) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨216,48⟩ ⟨2,-4⟩ 4) .skip) (.leaf ⟨2,5⟩ ⟨218,-4⟩ ⟨1,-5⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,9⟩ ⟨218,-8⟩ ⟨3,-5⟩ 2))) .skip)) (.splitX2 (.splitY2 .skip (.leaf ⟨2,5⟩ ⟨218,36⟩ ⟨3,-6⟩ 6)) (.splitY2 (.leaf ⟨-1,10⟩ ⟨218,54⟩ ⟨4,-5⟩ 4) (.leaf ⟨2,5⟩ ⟨184,24⟩ ⟨2,-3⟩ 4))))) .skip)
private theorem c_50 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-425984) (884736) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨8,13⟩ ⟨218,-40⟩ ⟨3,-6⟩ 3)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨1,8⟩ ⟨200,32⟩ ⟨2,-3⟩ 4)) (.leaf ⟨8,13⟩ ⟨218,-32⟩ ⟨3,-7⟩ 4))) (.splitY2 (.splitX3 (.leaf ⟨0,6⟩ ⟨154,56⟩ ⟨1,-3⟩ 4) (.leaf ⟨6,13⟩ ⟨218,28⟩ ⟨4,-5⟩ 3)) (.leaf ⟨3,5⟩ ⟨154,-2⟩ ⟨1,-3⟩ 3)))
private theorem c_51 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-425984) (868352) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨4,6⟩ ⟨218,12⟩ ⟨2,-5⟩ 5) (.splitX3 (.leaf ⟨2,3⟩ ⟨204,-32⟩ ⟨1,-3⟩ 3) (.leaf ⟨1,1⟩ ⟨160,0⟩ ⟨1,-2⟩ 3))) (.splitY2 (.leaf ⟨2,3⟩ ⟨214,-16⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,3⟩ ⟨192,-28⟩ ⟨1,-2⟩ 3)))
private theorem c_52 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-425984) (868352) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-425984) (868352) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.leaf ⟨1,7⟩ ⟨218,46⟩ ⟨4,-4⟩ 3)) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨2,3⟩ ⟨208,-6⟩ ⟨1,-3⟩ 3)) (.leaf ⟨2,3⟩ ⟨212,-6⟩ ⟨1,-3⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨2,3⟩ ⟨150,4⟩ ⟨1,-2⟩ 6)) .skip)) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨6,12⟩ ⟨218,-8⟩ ⟨4,-9⟩ 3)) (.leaf ⟨0,5⟩ ⟨214,56⟩ ⟨3,-4⟩ 3)) (.leaf ⟨2,3⟩ ⟨154,-8⟩ ⟨1,-3⟩ 4))))
private theorem c_54 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-425984) (901120) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-425984) (884736) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-425984) (884736) (32768) (32768) t_56 = true := combine_splitX2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨2,3⟩ ⟨218,16⟩ ⟨2,-5⟩ 5) (.leaf ⟨1,3⟩ ⟨180,-16⟩ ⟨1,-4⟩ 4)) (.splitX3 (.leaf ⟨1,3⟩ ⟨196,-32⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨136,-84⟩ ⟨-1,-2⟩ 4))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨3,4⟩ ⟨218,-16⟩ ⟨3,-7⟩ 3)) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨2,3⟩ ⟨160,-4⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,3⟩ ⟨152,-24⟩ ⟨1,-4⟩ 2)))))
private theorem c_57 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-425984) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨2,3⟩ ⟨214,4⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨48,-20⟩ ⟨0,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨194,-14⟩ ⟨1,-4⟩ 3)) (.leaf ⟨2,7⟩ ⟨218,18⟩ ⟨4,-7⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨156,16⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨2,1⟩ ⟨214,-20⟩ ⟨1,-4⟩ 7) (.leaf ⟨1,2⟩ ⟨148,-6⟩ ⟨1,-3⟩ 3))))
private theorem c_58 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-425984) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-425984) (884736) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨196,72⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨2,4⟩ ⟨218,-8⟩ ⟨3,-7⟩ 3) (.leaf ⟨1,1⟩ ⟨200,-28⟩ ⟨1,-5⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨168,16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨200,-32⟩ ⟨1,-5⟩ 6)))
private theorem c_60 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-425984) (884736) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨212,-48⟩ ⟨1,-5⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-64⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,1⟩ ⟨116,-16⟩ ⟨0,-1⟩ 3)))
private theorem c_61 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-425984) (884736) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-425984) (884736) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-425984) (884736) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨112,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,5⟩ ⟨218,32⟩ ⟨3,-5⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨140,-80⟩ ⟨0,-3⟩ 6))) (.splitY2 (.leaf ⟨2,3⟩ ⟨212,-32⟩ ⟨1,-3⟩ 5) (.leaf ⟨1,1⟩ ⟨192,-16⟩ ⟨1,-2⟩ 3)))
private theorem c_64 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-425984) (884736) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨1,-2⟩ 2) (.leaf ⟨1,1⟩ ⟨192,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-8⟩ ⟨1,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨184,-40⟩ ⟨1,-2⟩ 4))
private theorem c_65 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-425984) (884736) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-425984) (884736) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-425984) (884736) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := .splitY2 t_56 t_67
private theorem c_68 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-425984) (884736) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_56 c_67
private def t_69 : TwoVarTree := .splitX3 t_49 t_68
private theorem c_69 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-458752) (884736) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_49 c_68
private def t_70 : TwoVarTree := .splitY3 t_34 t_69
private theorem c_70 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-458752) (851968) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_34 c_69

def s3_tree_283 : TwoVarTree := t_70
theorem s3_cert_283 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-458752) (851968) (65536) (65536) s3_tree_283 = true := c_70

end DualSmale
