import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.leaf ⟨-1,62⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,49⟩ ⟨140,2⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,9⟩ ⟨126,0⟩ ⟨0,-5⟩ 3))))))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,7⟩ ⟨23,-1⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-2,63⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,19⟩ ⟨80,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨128,0⟩ ⟨-11,-128⟩ ⟨0,0⟩ 2))))))
private theorem c_0 : checkTwoVarTree true (294912) (802816) (32768) (16384) (-327680) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,64⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,40⟩ ⟨132,-12⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,4⟩ ⟨158,-38⟩ ⟨-3,-8⟩ 4))))) (.splitY3 (.leaf ⟨3,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨144,0⟩ ⟨-1,-7⟩ 3)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨152,-32⟩ ⟨-2,-7⟩ 3))) (.splitX2 (.leaf ⟨1,40⟩ ⟨144,-32⟩ ⟨0,0⟩ 5) (.leaf ⟨-3,10⟩ ⟨40,6⟩ ⟨0,0⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (278528) (835584) (16384) (16384) (-360448) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-17,-127⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,9⟩ ⟨204,-24⟩ ⟨0,-9⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨3,12⟩ ⟨158,0⟩ ⟨1,-8⟩ 4) (.leaf ⟨2,12⟩ ⟨140,-16⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨0,4⟩ ⟨80,4⟩ ⟨0,-3⟩ 4))))
private theorem c_2 : checkTwoVarTree true (311296) (827392) (16384) (8192) (-360448) (819200) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨4,23⟩ ⟨110,-16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨1,13⟩ ⟨180,-4⟩ ⟨1,-7⟩ 4) (.leaf ⟨2,9⟩ ⟨198,4⟩ ⟨1,-7⟩ 3)) (.splitX2 (.leaf ⟨1,9⟩ ⟨112,0⟩ ⟨1,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨80,-8⟩ ⟨-1,-2⟩ 3))))
private theorem c_3 : checkTwoVarTree true (311296) (843776) (16384) (8192) (-360448) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (311296) (835584) (16384) (16384) (-360448) (819200) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-360448) (819200) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,0⟩ ⟨1,-25⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,39⟩ ⟨122,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨5,39⟩ ⟨124,-32⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,10⟩ ⟨32,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,12⟩ ⟨84,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,23⟩ ⟨152,0⟩ ⟨2,-6⟩ 3) (.leaf ⟨2,23⟩ ⟨112,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,23⟩ ⟨136,-20⟩ ⟨0,0⟩ 3))))
private theorem c_6 : checkTwoVarTree true (278528) (835584) (16384) (16384) (-294912) (819200) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,23⟩ ⟨116,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-9,40⟩ ⟨144,16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,22⟩ ⟨184,-32⟩ ⟨0,-6⟩ 3)) (.leaf ⟨4,23⟩ ⟨106,-16⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨1,6⟩ ⟨56,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,23⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_7 : checkTwoVarTree true (311296) (835584) (16384) (16384) (-294912) (819200) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-294912) (819200) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (294912) (835584) (32768) (16384) (-327680) (819200) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitY2 t_0 t_9
private theorem c_10 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-327680) (819200) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 2) (.leaf ⟨5,35⟩ ⟨88,-4⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,21⟩ ⟨218,-8⟩ ⟨4,-10⟩ 3))) (.splitX2 (.leaf ⟨3,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨2,14⟩ ⟨152,0⟩ ⟨1,-5⟩ 4)))))
private theorem c_11 : checkTwoVarTree true (344064) (802816) (16384) (16384) (-360448) (819200) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 (.leaf ⟨4,10⟩ ⟨164,-14⟩ ⟨1,-7⟩ 5) (.leaf ⟨5,8⟩ ⟨204,-34⟩ ⟨0,-7⟩ 3)))) (.splitY3 (.leaf ⟨9,40⟩ ⟨144,-24⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,4⟩ ⟨122,8⟩ ⟨1,-4⟩ 4) (.leaf ⟨3,6⟩ ⟨204,-8⟩ ⟨1,-6⟩ 3)) (.splitX2 (.leaf ⟨4,12⟩ ⟨146,-16⟩ ⟨1,-5⟩ 3) (.leaf ⟨2,4⟩ ⟨122,-4⟩ ⟨0,-3⟩ 3)))))
private theorem c_12 : checkTwoVarTree true (376832) (802816) (16384) (16384) (-360448) (819200) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-360448) (819200) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,-15⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨12,61⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,63⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨6,41⟩ ⟨184,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,8⟩ ⟨162,-12⟩ ⟨-1,-6⟩ 4) (.leaf ⟨3,11⟩ ⟨134,-16⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨3,20⟩ ⟨80,-10⟩ ⟨0,0⟩ 5))))
private theorem c_14 : checkTwoVarTree true (344064) (802816) (16384) (16384) (-294912) (819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,56⟩ ⟨208,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,12⟩ ⟨156,0⟩ ⟨1,-6⟩ 3) (.leaf ⟨4,8⟩ ⟨172,-4⟩ ⟨0,-5⟩ 3)) (.leaf ⟨11,39⟩ ⟨144,-24⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨6,23⟩ ⟨136,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨5,20⟩ ⟨84,-16⟩ ⟨0,0⟩ 6) (.leaf ⟨1,3⟩ ⟨40,-4⟩ ⟨0,-1⟩ 4))))
private theorem c_15 : checkTwoVarTree true (376832) (802816) (16384) (16384) (-294912) (819200) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-294912) (819200) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-327680) (819200) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitY3 (.leaf ⟨5,25⟩ ⟨108,-18⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨0,-5⟩ 4) (.leaf ⟨4,5⟩ ⟨212,-60⟩ ⟨-1,-8⟩ 3)) (.splitX2 (.leaf ⟨2,4⟩ ⟨166,-22⟩ ⟨-1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨120,-8⟩ ⟨-1,-3⟩ 3))))
private theorem c_18 : checkTwoVarTree true (344064) (827392) (16384) (8192) (-360448) (819200) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨87,-1⟩ ⟨0,-2⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨150,-12⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-40⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,-2⟩ ⟨-1,-3⟩ 5)))
private theorem c_19 : checkTwoVarTree true (344064) (843776) (16384) (8192) (-360448) (819200) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-360448) (819200) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-2⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨2,6⟩ ⟨158,-6⟩ ⟨1,-5⟩ 3) (.leaf ⟨2,4⟩ ⟨194,0⟩ ⟨1,-5⟩ 2)) (.leaf ⟨1,11⟩ ⟨132,0⟩ ⟨1,-3⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨-1,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨192,-32⟩ ⟨-1,-3⟩ 3))))
private theorem c_21 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-360448) (819200) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-360448) (819200) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,12⟩ ⟨86,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,12⟩ ⟨152,-16⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨128,-8⟩ ⟨-1,-3⟩ 2)) (.leaf ⟨3,23⟩ ⟨142,-8⟩ ⟨0,0⟩ 3))) (.leaf ⟨3,12⟩ ⟨82,-16⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨5,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,6⟩ ⟨60,-2⟩ ⟨0,0⟩ 3)))
private theorem c_23 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-294912) (819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-327680) (819200) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_17 t_24
private theorem c_25 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-327680) (819200) (65536) (32768) t_25 = true := combine_splitY2 (by decide) c_17 c_24
private def t_26 : TwoVarTree := .splitX2 t_10 t_25
private theorem c_26 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-327680) (819200) (65536) (32768) t_26 = true := combine_splitX2 (by decide) c_10 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,24⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,23⟩ ⟨156,-16⟩ ⟨1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨-1,-3⟩ 5)) (.leaf ⟨1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,2⟩ ⟨204,-10⟩ ⟨-1,-4⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨-1,-4⟩ 5) (.leaf ⟨0,2⟩ ⟨176,2⟩ ⟨-1,-5⟩ 3))))
private theorem c_27 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-360448) (819200) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨96,-16⟩ ⟨0,-2⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-2⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨136,-2⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨31,4⟩ ⟨0,-1⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨0,-1⟩ 2) (.leaf ⟨1,6⟩ ⟨52,-8⟩ ⟨0,0⟩ 5)))
private theorem c_28 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-360448) (819200) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-360448) (819200) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,12⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨72,-8⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,6⟩ ⟨52,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨104,-12⟩ ⟨0,0⟩ 3)))
private theorem c_30 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-294912) (819200) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-327680) (819200) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,6⟩ ⟨70,-2⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨190,0⟩ ⟨-1,-2⟩ 3)) (.splitY2 (.leaf ⟨1,12⟩ ⟨168,-12⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨31,2⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨200,56⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-327680) (819200) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-327680) (819200) (65536) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨52,-3⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨41,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨79,0⟩ ⟨0,-2⟩ 3))) (.leaf ⟨3,12⟩ ⟨128,-12⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,3⟩ ⟨53,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨184,-58⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-76⟩ ⟨-1,-2⟩ 3)))
private theorem c_34 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-360448) (819200) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨34,4⟩ ⟨0,0⟩ 4))
private theorem c_35 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-294912) (819200) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-327680) (819200) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-76⟩ ⟨-1,-2⟩ 4) (.leaf ⟨0,2⟩ ⟨212,0⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨200,72⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_37 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-327680) (819200) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-327680) (819200) (65536) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-327680) (819200) (65536) (32768) t_39 = true := combine_splitX2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := .splitY2 t_26 t_39
private theorem c_40 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-327680) (819200) (65536) (32768) t_40 = true := combine_splitY2 (by decide) c_26 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨166,8⟩ ⟨1,-8⟩ 3))))))) .skip)
private theorem c_41 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-360448) (884736) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,9⟩ ⟨138,0⟩ ⟨2,-5⟩ 3))) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨0,9⟩ ⟨218,12⟩ ⟨3,-9⟩ 3) (.leaf ⟨2,2⟩ ⟨156,0⟩ ⟨1,-5⟩ 3)))))
private theorem c_42 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-376832) (868352) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨140,-16⟩ ⟨-1,-6⟩ 6) (.leaf ⟨1,2⟩ ⟨176,-16⟩ ⟨-1,-6⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,5⟩ ⟨116,0⟩ ⟨1,-5⟩ 5) (.leaf ⟨2,6⟩ ⟨178,0⟩ ⟨1,-6⟩ 3)) (.splitX2 (.leaf ⟨0,1⟩ ⟨126,-6⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨142,-16⟩ ⟨-1,-3⟩ 3)))))
private theorem c_43 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-344064) (868352) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-360448) (868352) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-360448) (901120) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-360448) (884736) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_41 t_46
private theorem c_47 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-360448) (884736) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨160,-8⟩ ⟨-2,-9⟩ 5)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨152,0⟩ ⟨-1,-8⟩ 3)) (.leaf ⟨1,4⟩ ⟨126,-4⟩ ⟨-1,-4⟩ 8)) (.splitX2 (.leaf ⟨0,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨108,12⟩ ⟨-1,-4⟩ 3))))
private theorem c_48 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-360448) (868352) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 .skip (.leaf ⟨0,5⟩ ⟨140,0⟩ ⟨1,-7⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨1,8⟩ ⟨110,2⟩ ⟨1,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨110,16⟩ ⟨-1,-4⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨56,-16⟩ ⟨-1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨70,-8⟩ ⟨-1,-2⟩ 3))))
private theorem c_49 : checkTwoVarTree true (311296) (860160) (16384) (8192) (-360448) (868352) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨104,-16⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,2⟩ ⟨128,0⟩ ⟨-1,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨68,-8⟩ ⟨-1,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨74,-16⟩ ⟨-1,-2⟩ 3)))
private theorem c_50 : checkTwoVarTree true (311296) (876544) (16384) (8192) (-360448) (868352) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-360448) (868352) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-360448) (868352) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨54,-16⟩ ⟨-1,-2⟩ 3))))))
private theorem c_53 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-360448) (901120) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-360448) (884736) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨26,8⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨122,-4⟩ ⟨-1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨150,32⟩ ⟨0,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨144,2⟩ ⟨-1,-5⟩ 2))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨-1,-5⟩ 3)))))
private theorem c_55 : checkTwoVarTree true (278528) (892928) (16384) (8192) (-360448) (884736) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨74,4⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,2⟩ ⟨101,2⟩ ⟨0,-2⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨108,32⟩ ⟨1,-6⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨146,-12⟩ ⟨-1,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨110,-4⟩ ⟨-1,-4⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨132,40⟩ ⟨1,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨120,2⟩ ⟨-1,-5⟩ 3))))
private theorem c_56 : checkTwoVarTree true (278528) (909312) (16384) (8192) (-360448) (884736) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-360448) (884736) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,-16⟩ ⟨-1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨132,32⟩ ⟨1,-5⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨86,8⟩ ⟨1,-4⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨108,-4⟩ ⟨-1,-5⟩ 6) (.leaf ⟨0,0⟩ ⟨76,-2⟩ ⟨-1,-2⟩ 4))))
private theorem c_58 : checkTwoVarTree true (311296) (892928) (16384) (8192) (-360448) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨148,32⟩ ⟨1,-5⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-4⟩ 6) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨-1,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨120,32⟩ ⟨1,-5⟩ 5)))
private theorem c_59 : checkTwoVarTree true (311296) (909312) (16384) (8192) (-360448) (884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-360448) (884736) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-360448) (884736) (32768) (32768) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitY2 t_54 t_61
private theorem c_62 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-360448) (884736) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_54 c_61
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,4⟩ ⟨98,-16⟩ ⟨0,-5⟩ 3) (.leaf ⟨0,4⟩ ⟨114,18⟩ ⟨2,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨57,8⟩ ⟨0,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨118,-16⟩ ⟨-1,-3⟩ 3))) .skip)
private theorem c_63 : checkTwoVarTree true (344064) (860160) (16384) (8192) (-360448) (884736) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨61,0⟩ ⟨0,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨38,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨-2,6⟩ ⟨166,26⟩ ⟨3,-7⟩ 5)) (.splitX2 (.leaf ⟨0,4⟩ ⟨196,16⟩ ⟨1,-9⟩ 4) (.leaf ⟨0,2⟩ ⟨158,-32⟩ ⟨-1,-7⟩ 3))))
private theorem c_64 : checkTwoVarTree true (344064) (876544) (16384) (8192) (-360448) (884736) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-360448) (884736) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨128,0⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨170,0⟩ ⟨1,-5⟩ 3)) (.leaf ⟨0,0⟩ ⟨164,-16⟩ ⟨-1,-3⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨66,8⟩ ⟨1,-3⟩ 3)) (.leaf ⟨1,6⟩ ⟨192,32⟩ ⟨3,-7⟩ 3))))
private theorem c_66 : checkTwoVarTree true (376832) (860160) (16384) (8192) (-360448) (884736) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-3⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨0,5⟩ ⟨132,8⟩ ⟨2,-5⟩ 3) (.leaf ⟨0,5⟩ ⟨136,2⟩ ⟨2,-5⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨118,-16⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-16⟩ ⟨-1,-3⟩ 3))))
private theorem c_67 : checkTwoVarTree true (376832) (876544) (16384) (8192) (-360448) (884736) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-360448) (884736) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-360448) (884736) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨178,2⟩ ⟨1,-8⟩ 3) (.leaf ⟨0,4⟩ ⟨170,-16⟩ ⟨1,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-5⟩ 8))) (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-28⟩ ⟨0,-5⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨166,-8⟩ ⟨0,-5⟩ 3))))
private theorem c_70 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-360448) (884736) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨51,-7⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨0,-5⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨92,-26⟩ ⟨0,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨0,-5⟩ 4)))
private theorem c_71 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-360448) (884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-360448) (884736) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-360448) (884736) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .splitX2 t_62 t_73
private theorem c_74 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-360448) (884736) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_62 c_73
private def t_75 : TwoVarTree := .splitY2 t_47 t_74
private theorem c_75 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-360448) (884736) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_47 c_74
private def t_76 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨2,12⟩ ⟨154,-16⟩ ⟨-1,-5⟩ 3) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,8⟩ ⟨102,0⟩ ⟨1,-6⟩ 4)) (.splitY2 (.leaf ⟨0,4⟩ ⟨136,-4⟩ ⟨-1,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨134,-4⟩ ⟨-2,-5⟩ 3))))))
private theorem c_76 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-311296) (868352) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,23⟩ ⟨112,-12⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨2,23⟩ ⟨118,-10⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,6⟩ ⟨66,-16⟩ ⟨-1,-3⟩ 4)))) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨2,11⟩ ⟨92,0⟩ ⟨1,-4⟩ 3) .skip)) (.splitY2 .skip (.leaf ⟨1,22⟩ ⟨156,-16⟩ ⟨1,-7⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨2,11⟩ ⟨92,0⟩ ⟨1,-4⟩ 4) (.leaf ⟨3,23⟩ ⟨136,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,23⟩ ⟨140,-14⟩ ⟨0,0⟩ 4)))))
private theorem c_77 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-278528) (868352) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-294912) (868352) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .skip
private theorem c_79 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-294912) (901120) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-294912) (884736) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,39⟩ ⟨148,-22⟩ ⟨0,0⟩ 5))))) (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,4⟩ ⟨70,-6⟩ ⟨0,-3⟩ 4)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,8⟩ ⟨140,4⟩ ⟨1,-6⟩ 4)) (.leaf ⟨1,3⟩ ⟨132,0⟩ ⟨0,-5⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨4,12⟩ ⟨124,-14⟩ ⟨1,-8⟩ 4) (.leaf ⟨4,12⟩ ⟨160,-16⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨3,11⟩ ⟨90,-16⟩ ⟨0,-2⟩ 5)))))
private theorem c_81 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-294912) (868352) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨152,-4⟩ ⟨-1,-7⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨80,-8⟩ ⟨-1,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨156,-32⟩ ⟨-2,-7⟩ 4))) (.splitX2 (.splitY2 (.leaf ⟨4,39⟩ ⟨160,-18⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨90,-2⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨3,12⟩ ⟨152,-18⟩ ⟨-1,-4⟩ 4)))
private theorem c_82 : checkTwoVarTree true (344064) (827392) (16384) (8192) (-294912) (868352) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨160,-2⟩ ⟨-1,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨128,-16⟩ ⟨-2,-3⟩ 3)) (.leaf ⟨3,24⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_83 : checkTwoVarTree true (344064) (843776) (16384) (8192) (-294912) (868352) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-294912) (868352) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,8⟩ ⟨172,8⟩ ⟨1,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-1,-3⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨31,4⟩ ⟨0,-1⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨35,0⟩ ⟨0,-1⟩ 2)) (.leaf ⟨2,11⟩ ⟨164,-16⟩ ⟨1,-5⟩ 4)))
private theorem c_85 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-294912) (868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-294912) (868352) (32768) (16384) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_81 t_86
private theorem c_87 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-294912) (868352) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_81 c_86
private def t_88 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,4⟩ ⟨148,4⟩ ⟨1,-7⟩ 4))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,2⟩ ⟨160,-20⟩ ⟨-2,-9⟩ 5)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨124,-8⟩ ⟨-1,-4⟩ 2) .skip))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨104,8⟩ ⟨-1,-4⟩ 8) (.leaf ⟨0,0⟩ ⟨102,-4⟩ ⟨-1,-4⟩ 3)) (.leaf ⟨0,0⟩ ⟨70,-12⟩ ⟨-1,-2⟩ 4))))))
private theorem c_88 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-294912) (901120) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-294912) (884736) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX2 t_80 t_89
private theorem c_90 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-294912) (884736) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_80 c_89
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,23⟩ ⟨142,-16⟩ ⟨2,-6⟩ 7) (.leaf ⟨-2,11⟩ ⟨158,20⟩ ⟨-1,-5⟩ 3)) (.leaf ⟨2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨1,23⟩ ⟨156,-14⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨80,-16⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_91 : checkTwoVarTree true (278528) (860160) (16384) (8192) (-294912) (884736) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨58,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨1,6⟩ ⟨70,-8⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨130,16⟩ ⟨-1,-6⟩ 2) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,6⟩ ⟨66,-8⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨138,0⟩ ⟨3,-8⟩ 2) .skip) (.leaf ⟨1,12⟩ ⟨102,-16⟩ ⟨0,0⟩ 3)))))
private theorem c_92 : checkTwoVarTree true (278528) (876544) (16384) (8192) (-294912) (884736) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-294912) (884736) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,-8⟩ ⟨-2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨138,-16⟩ ⟨-2,-5⟩ 3)) (.splitX2 (.leaf ⟨2,11⟩ ⟨148,-8⟩ ⟨1,-8⟩ 3) (.leaf ⟨0,2⟩ ⟨174,44⟩ ⟨0,-7⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨2,11⟩ ⟨166,-16⟩ ⟨1,-8⟩ 2) .skip)))))
private theorem c_94 : checkTwoVarTree true (311296) (860160) (16384) (8192) (-294912) (884736) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨170,-16⟩ ⟨-2,-5⟩ 4) (.leaf ⟨-4,11⟩ ⟨154,50⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨100,-14⟩ ⟨-2,-5⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨-2,-5⟩ 4) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨-2,-5⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨1,11⟩ ⟨132,0⟩ ⟨2,-7⟩ 5) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨-2,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨124,48⟩ ⟨1,-7⟩ 5))))
private theorem c_95 : checkTwoVarTree true (311296) (876544) (16384) (8192) (-294912) (884736) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-294912) (884736) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX2 t_93 t_96
private theorem c_97 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-294912) (884736) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_93 c_96
private def t_98 : TwoVarTree := (.splitY3 (.leaf ⟨-1,3⟩ ⟨40,8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,84⟩ ⟨1,-9⟩ 2) .skip) (.leaf ⟨0,4⟩ ⟨192,64⟩ ⟨1,-9⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨120,20⟩ ⟨-1,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨138,24⟩ ⟨-1,-6⟩ 3))) (.splitX2 (.leaf ⟨-4,11⟩ ⟨122,32⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨156,-16⟩ ⟨0,0⟩ 3))))
private theorem c_98 : checkTwoVarTree true (278528) (892928) (16384) (8192) (-294912) (884736) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.leaf ⟨0,2⟩ ⟨62,1⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨200,84⟩ ⟨1,-8⟩ 3) (.leaf ⟨0,4⟩ ⟨65,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨78,-3⟩ ⟨0,0⟩ 3)))
private theorem c_99 : checkTwoVarTree true (278528) (909312) (16384) (8192) (-294912) (884736) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-294912) (884736) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,9⟩ ⟨210,72⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨136,44⟩ ⟨1,-6⟩ 3)) (.leaf ⟨-5,11⟩ ⟨156,70⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,4⟩ ⟨77,-7⟩ ⟨0,0⟩ 6)))
private theorem c_101 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-294912) (884736) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-294912) (884736) (32768) (32768) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY2 t_97 t_102
private theorem c_103 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-294912) (884736) (32768) (32768) t_103 = true := combine_splitY2 (by decide) c_97 c_102
private def t_104 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨0,-5⟩ 8) (.leaf ⟨0,0⟩ ⟨176,20⟩ ⟨0,-7⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨-1,-8⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨130,-14⟩ ⟨-1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨112,-4⟩ ⟨-1,-4⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨152,6⟩ ⟨-1,-9⟩ 6) (.leaf ⟨0,0⟩ ⟨136,32⟩ ⟨0,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨-1,-4⟩ 4))))
private theorem c_104 : checkTwoVarTree true (344064) (860160) (16384) (8192) (-294912) (884736) (32768) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY3 (.leaf ⟨-1,3⟩ ⟨39,18⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨74,16⟩ ⟨0,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨66,2⟩ ⟨0,-3⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨136,40⟩ ⟨1,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨0,-7⟩ 3))))
private theorem c_105 : checkTwoVarTree true (344064) (876544) (16384) (8192) (-294912) (884736) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-294912) (884736) (32768) (32768) t_106 = true := combine_splitY2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨72,-4⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-2⟩ ⟨-1,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨140,-16⟩ ⟨-1,-4⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨-1,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨136,32⟩ ⟨1,-5⟩ 2)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-48⟩ ⟨-1,-2⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨170,-16⟩ ⟨-1,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨208,-24⟩ ⟨-1,-5⟩ 3))))
private theorem c_107 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-294912) (884736) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-294912) (884736) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,4⟩ ⟨204,0⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨78,2⟩ ⟨0,-3⟩ 4) (.leaf ⟨0,2⟩ ⟨103,4⟩ ⟨0,-2⟩ 3))) (.leaf ⟨0,0⟩ ⟨204,6⟩ ⟨-1,-3⟩ 7)) (.splitY2 (.leaf ⟨-3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨73,0⟩ ⟨0,0⟩ 3)))
private theorem c_109 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-294912) (884736) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-294912) (884736) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitX2 t_103 t_110
private theorem c_111 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-294912) (884736) (32768) (32768) t_111 = true := combine_splitX2 (by decide) c_103 c_110
private def t_112 : TwoVarTree := .splitY2 t_90 t_111
private theorem c_112 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-294912) (884736) (32768) (32768) t_112 = true := combine_splitY2 (by decide) c_90 c_111
private def t_113 : TwoVarTree := .splitX3 t_75 t_112
private theorem c_113 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-327680) (884736) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_75 c_112
private def t_114 : TwoVarTree := .splitY3 t_40 t_113
private theorem c_114 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-327680) (851968) (65536) (65536) t_114 = true := combine_splitY3 (by decide) c_40 c_113

def s3_tree_284 : TwoVarTree := t_114
theorem s3_cert_284 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-327680) (851968) (65536) (65536) s3_tree_284 = true := c_114

end DualSmale
