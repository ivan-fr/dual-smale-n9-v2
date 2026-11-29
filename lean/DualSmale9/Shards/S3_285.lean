import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨7,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨168,20⟩ ⟨3,-5⟩ 3) (.leaf ⟨3,14⟩ ⟨200,16⟩ ⟨3,-5⟩ 3)) (.splitX2 (.leaf ⟨2,5⟩ ⟨144,-20⟩ ⟨0,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨87,-8⟩ ⟨0,-2⟩ 4))))
private theorem c_0 : checkTwoVarTree true (409600) (794624) (16384) (8192) (-360448) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨7,23⟩ ⟨128,-2⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨122,-24⟩ ⟨0,-3⟩ 3) (.leaf ⟨2,3⟩ ⟨192,-40⟩ ⟨0,-4⟩ 3)) (.leaf ⟨2,7⟩ ⟨166,-16⟩ ⟨0,-3⟩ 4)))
private theorem c_1 : checkTwoVarTree true (409600) (811008) (16384) (8192) (-360448) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-360448) (819200) (32768) (32768) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,22⟩ ⟨204,-8⟩ ⟨1,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,7⟩ ⟨152,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨2,8⟩ ⟨184,0⟩ ⟨1,-3⟩ 2)) (.leaf ⟨3,11⟩ ⟨126,0⟩ ⟨1,-2⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨72,-4⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨0,-1⟩ 3))))
private theorem c_3 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-360448) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-360448) (819200) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,23⟩ ⟨132,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨8,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨4,11⟩ ⟨106,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨8,23⟩ ⟨144,-22⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨7,22⟩ ⟨114,-16⟩ ⟨0,0⟩ 7) (.leaf ⟨3,5⟩ ⟨200,-16⟩ ⟨0,-3⟩ 4)))
private theorem c_5 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-294912) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-327680) (819200) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨94,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨58,-4⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨168,-16⟩ ⟨0,-3⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-64⟩ ⟨0,-3⟩ 2) (.leaf ⟨3,3⟩ ⟨188,-32⟩ ⟨0,-3⟩ 3))) (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-60⟩ ⟨0,-3⟩ 3)))
private theorem c_7 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-360448) (819200) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨4,11⟩ ⟨92,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨3,12⟩ ⟨196,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨51,-1⟩ ⟨0,0⟩ 4))
private theorem c_8 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-294912) (819200) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-327680) (819200) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-327680) (819200) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,6⟩ ⟨70,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨2,5⟩ ⟨70,0⟩ ⟨1,-2⟩ 4)))) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨5,9⟩ ⟨218,8⟩ ⟨3,-7⟩ 4) (.leaf ⟨3,5⟩ ⟨152,-16⟩ ⟨1,-4⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨5,9⟩ ⟨208,-6⟩ ⟨3,-6⟩ 3) (.leaf ⟨2,3⟩ ⟨132,-8⟩ ⟨1,-3⟩ 3)) (.leaf ⟨3,7⟩ ⟨154,4⟩ ⟨2,-5⟩ 4))))
private theorem c_11 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-360448) (868352) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨2,6⟩ ⟨212,-20⟩ ⟨1,-7⟩ 3) (.leaf ⟨4,9⟩ ⟨132,0⟩ ⟨2,-3⟩ 4)) (.splitX2 (.leaf ⟨2,6⟩ ⟨182,-14⟩ ⟨1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨66,-15⟩ ⟨0,-2⟩ 4))) (.splitX3 (.leaf ⟨1,3⟩ ⟨188,-16⟩ ⟨1,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨152,-2⟩ ⟨0,-3⟩ 4)))
private theorem c_12 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-360448) (868352) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨3,3⟩ ⟨192,-56⟩ ⟨0,-4⟩ 8) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 5)) (.splitX3 (.leaf ⟨2,3⟩ ⟨194,12⟩ ⟨2,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,-3⟩ 2)))
private theorem c_13 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-360448) (868352) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-360448) (868352) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-360448) (868352) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,5⟩ ⟨124,16⟩ ⟨2,-3⟩ 3) (.leaf ⟨2,4⟩ ⟨210,30⟩ ⟨3,-5⟩ 3))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,3⟩ ⟨166,0⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,4⟩ ⟨70,4⟩ ⟨1,-2⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨2,6⟩ ⟨212,16⟩ ⟨3,-7⟩ 3) (.leaf ⟨3,6⟩ ⟨218,12⟩ ⟨3,-7⟩ 3)) (.leaf ⟨0,2⟩ ⟨62,8⟩ ⟨1,-2⟩ 4)))))
private theorem c_16 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-360448) (901120) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-360448) (884736) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨7,6⟩ ⟨200,-72⟩ ⟨-1,-8⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨142,-22⟩ ⟨-1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨164,-16⟩ ⟨-1,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨110,-16⟩ ⟨-1,-3⟩ 7))) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨160,0⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨188,-40⟩ ⟨-1,-5⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨-1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨144,-10⟩ ⟨-1,-3⟩ 3))))
private theorem c_18 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-294912) (868352) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,3⟩ ⟨152,-34⟩ ⟨-1,-6⟩ 3)))))
private theorem c_19 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-294912) (901120) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-294912) (884736) (32768) (32768) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,6⟩ ⟨142,0⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-40⟩ ⟨-1,-2⟩ 4)) (.splitX2 (.leaf ⟨3,11⟩ ⟨124,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨0,-3⟩ 2))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨136,0⟩ ⟨1,-5⟩ 3)))))
private theorem c_21 : checkTwoVarTree true (442368) (794624) (16384) (8192) (-294912) (884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-18⟩ ⟨-1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨160,-32⟩ ⟨-1,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,-32⟩ ⟨-1,-3⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,3⟩ ⟨168,-2⟩ ⟨1,-5⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,3⟩ ⟨184,-32⟩ ⟨-1,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨128,-8⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,-18⟩ ⟨-1,-3⟩ 7))))
private theorem c_22 : checkTwoVarTree true (442368) (811008) (16384) (8192) (-294912) (884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-294912) (884736) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-294912) (884736) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨46,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨0,0⟩ ⟨37,0⟩ ⟨0,-1⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨114,22⟩ ⟨2,-5⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨3,6⟩ ⟨124,0⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨57,8⟩ ⟨0,-2⟩ 3)) (.leaf ⟨0,0⟩ ⟨156,-32⟩ ⟨-1,-6⟩ 4))))
private theorem c_25 : checkTwoVarTree true (409600) (827392) (16384) (8192) (-294912) (884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨3,11⟩ ⟨108,-12⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨37,0⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨53,0⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨69,0⟩ ⟨0,-2⟩ 3))))
private theorem c_26 : checkTwoVarTree true (409600) (843776) (16384) (8192) (-294912) (884736) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-294912) (884736) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,11⟩ ⟨188,-12⟩ ⟨1,-3⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨138,18⟩ ⟨2,-5⟩ 3) (.leaf ⟨1,1⟩ ⟨124,-34⟩ ⟨-1,-2⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨140,-16⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨168,-32⟩ ⟨-1,-3⟩ 2)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨50,-12⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨100,-9⟩ ⟨0,-2⟩ 3))))
private theorem c_28 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-294912) (884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-294912) (884736) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_24 t_29
private theorem c_30 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-294912) (884736) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitX3 t_17 t_30
private theorem c_31 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-327680) (884736) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_17 c_30
private def t_32 : TwoVarTree := .splitY3 t_10 t_31
private theorem c_32 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-327680) (851968) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_10 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-32⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨82,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨152,16⟩ ⟨1,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨5,5⟩ ⟨192,-40⟩ ⟨0,-2⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨4,11⟩ ⟨170,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,7⟩ ⟨200,0⟩ ⟨0,0⟩ 3)))
private theorem c_33 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-327680) (819200) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨3,6⟩ ⟨154,-6⟩ ⟨1,-4⟩ 2) (.leaf ⟨3,6⟩ ⟨170,12⟩ ⟨2,-3⟩ 3)) (.splitX2 (.leaf ⟨2,4⟩ ⟨198,-8⟩ ⟨1,-4⟩ 3) (.leaf ⟨3,3⟩ ⟨176,-52⟩ ⟨0,-3⟩ 3))) (.splitX3 (.leaf ⟨2,3⟩ ⟨216,-20⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨80,-6⟩ ⟨0,-1⟩ 4))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨4,5⟩ ⟨70,-28⟩ ⟨0,-4⟩ 5)) .skip) (.splitY2 .skip (.leaf ⟨5,6⟩ ⟨218,-16⟩ ⟨2,-7⟩ 7))))
private theorem c_34 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-360448) (884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,3⟩ ⟨200,-72⟩ ⟨0,-3⟩ 4) (.leaf ⟨3,7⟩ ⟨192,8⟩ ⟨2,-3⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨3,7⟩ ⟨218,12⟩ ⟨2,-4⟩ 3)) (.leaf ⟨3,9⟩ ⟨218,20⟩ ⟨3,-5⟩ 4))) (.splitY3 (.leaf ⟨5,5⟩ ⟨218,-64⟩ ⟨1,-4⟩ 3) (.splitX3 (.leaf ⟨2,3⟩ ⟨218,-20⟩ ⟨1,-5⟩ 3) (.leaf ⟨1,3⟩ ⟨176,16⟩ ⟨2,-3⟩ 4))))
private theorem c_35 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-360448) (884736) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-360448) (884736) (32768) (32768) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨2,3⟩ ⟨184,-32⟩ ⟨0,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,7⟩ ⟨214,-6⟩ ⟨1,-7⟩ 3) (.leaf ⟨5,14⟩ ⟨218,22⟩ ⟨5,-8⟩ 3)) (.splitX2 (.leaf ⟨2,3⟩ ⟨128,-4⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨38,-8⟩ ⟨0,-1⟩ 4))))
private theorem c_37 : checkTwoVarTree true (475136) (794624) (16384) (8192) (-294912) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.leaf ⟨4,3⟩ ⟨184,-48⟩ ⟨0,-3⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨180,-16⟩ ⟨1,-5⟩ 3) (.leaf ⟨4,5⟩ ⟨212,-44⟩ ⟨1,-6⟩ 2)) (.leaf ⟨4,3⟩ ⟨204,-48⟩ ⟨0,-5⟩ 7)))
private theorem c_38 : checkTwoVarTree true (475136) (811008) (16384) (8192) (-294912) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-294912) (884736) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨1,-2⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨138,28⟩ ⟨2,-3⟩ 2) (.leaf ⟨4,5⟩ ⟨204,-4⟩ ⟨2,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨88,-4⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨176,-64⟩ ⟨0,-3⟩ 3))))
private theorem c_40 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-294912) (884736) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-294912) (884736) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_36 t_41
private theorem c_42 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-327680) (884736) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_36 c_41
private def t_43 : TwoVarTree := .splitY3 t_33 t_42
private theorem c_43 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-327680) (851968) (65536) (65536) t_43 = true := combine_splitY3 (by decide) c_33 c_42
private def t_44 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-72⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨3,3⟩ ⟨200,-44⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_44 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-327680) (819200) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨1,-2⟩ 3)) (.splitX3 (.leaf ⟨1,5⟩ ⟨218,14⟩ ⟨2,-5⟩ 4) (.leaf ⟨2,3⟩ ⟨184,-24⟩ ⟨1,-4⟩ 6))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨2,3⟩ ⟨200,-40⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨1,-2⟩ 4))))
private theorem c_45 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-360448) (884736) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨160,-16⟩ ⟨1,-2⟩ 3) (.splitX3 (.leaf ⟨3,3⟩ ⟨212,-70⟩ ⟨1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨1,-2⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨1,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,-2⟩ 5)))
private theorem c_46 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-360448) (884736) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-360448) (884736) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-64⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨168,-32⟩ ⟨0,-3⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨1,-2⟩ 3)))
private theorem c_48 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-294912) (884736) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-327680) (884736) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY3 t_44 t_49
private theorem c_50 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-327680) (851968) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .splitY2 t_43 t_50
private theorem c_51 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-327680) (851968) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_43 c_50
private def t_52 : TwoVarTree := .splitX2 t_32 t_51
private theorem c_52 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-327680) (851968) (65536) (65536) t_52 = true := combine_splitX2 (by decide) c_32 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨184,84⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))
private theorem c_53 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-327680) (819200) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨172,-16⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨0,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,4⟩ ⟨218,-16⟩ ⟨2,-9⟩ 3) (.leaf ⟨1,3⟩ ⟨176,-16⟩ ⟨1,-5⟩ 3)) (.splitX2 (.leaf ⟨2,2⟩ ⟨154,-8⟩ ⟨1,-6⟩ 3) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨0,-3⟩ 3))))
private theorem c_54 : checkTwoVarTree true (409600) (860160) (16384) (8192) (-360448) (884736) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨1,3⟩ ⟨128,0⟩ ⟨1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨124,16⟩ ⟨1,-3⟩ 3)))
private theorem c_55 : checkTwoVarTree true (409600) (876544) (16384) (8192) (-360448) (884736) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-360448) (884736) (32768) (32768) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨184,-52⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨1,1⟩ ⟨98,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨152,-32⟩ ⟨0,-3⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-80⟩ ⟨0,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨192,-32⟩ ⟨0,-3⟩ 6)))
private theorem c_57 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-360448) (884736) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-360448) (884736) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨92,-15⟩ ⟨0,-2⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨41,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨164,-16⟩ ⟨0,-5⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 5))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨92,-36⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨50,-8⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨192,-86⟩ ⟨-1,-2⟩ 3)))
private theorem c_59 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-294912) (884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-327680) (884736) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY3 t_53 t_60
private theorem c_61 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-327680) (851968) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_53 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨200,84⟩ ⟨0,0⟩ 7) (.leaf ⟨0,1⟩ ⟨208,68⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨1,-4⟩ 2) (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨1,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,-32⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 4)) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨212,-72⟩ ⟨0,0⟩ 3))))
private theorem c_62 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-327680) (851968) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-327680) (851968) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,3⟩ ⟨204,-68⟩ ⟨0,0⟩ 2))
private theorem c_64 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-327680) (819200) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-40⟩ ⟨1,-3⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨112,2⟩ ⟨1,-2⟩ 2))) (.leaf ⟨0,0⟩ ⟨200,-12⟩ ⟨1,-3⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-24⟩ ⟨1,-2⟩ 2))) (.splitX2 (.leaf ⟨-2,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,3⟩ ⟨208,-60⟩ ⟨0,0⟩ 3)))
private theorem c_65 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-327680) (884736) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-327680) (851968) (65536) (65536) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY3 (.leaf ⟨2,1⟩ ⟨204,-68⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-32⟩ ⟨1,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨212,-68⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,1⟩ ⟨212,-68⟩ ⟨0,0⟩ 4)))
private theorem c_67 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-327680) (851968) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-327680) (851968) (65536) (65536) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_63 t_68
private theorem c_69 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-327680) (851968) (65536) (65536) t_69 = true := combine_splitX2 (by decide) c_63 c_68
private def t_70 : TwoVarTree := .splitY2 t_52 t_69
private theorem c_70 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-327680) (851968) (65536) (65536) t_70 = true := combine_splitY2 (by decide) c_52 c_69

def s3_tree_285 : TwoVarTree := t_70
theorem s3_cert_285 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-327680) (851968) (65536) (65536) s3_tree_285 = true := c_70

end DualSmale
