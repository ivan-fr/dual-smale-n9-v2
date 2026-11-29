import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (65536) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨3,11⟩ ⟨112,-8⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨3,11⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip)))
private theorem c_1 : checkTwoVarTree true (294912) (802816) (32768) (16384) (32768) (884736) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-29,-125⟩ 2) (.splitX2 .skip (.leaf ⟨-13,65⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.splitX2 .skip (.splitX3 (.leaf ⟨-4,40⟩ ⟨29,7⟩ ⟨136,0⟩ 6) (.leaf ⟨-3,41⟩ ⟨98,22⟩ ⟨136,0⟩ 5))) (.splitX2 .skip (.splitX3 (.leaf ⟨-5,41⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨-2,21⟩ ⟨0,0⟩ ⟨64,0⟩ 3))))) .skip)
private theorem c_2 : checkTwoVarTree true (294912) (802816) (32768) (16384) (98304) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (294912) (802816) (32768) (16384) (65536) (884736) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,6⟩ ⟨88,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨96,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨112,-8⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX2 .skip (.leaf ⟨2,11⟩ ⟨144,-8⟩ ⟨0,0⟩ 3)) .skip))) (.splitY3 (.leaf ⟨3,8⟩ ⟨200,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨81,-14⟩ ⟨0,0⟩ 4) (.leaf ⟨1,6⟩ ⟨89,-8⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,2⟩ ⟨38,8⟩ ⟨3,0⟩ 3) .skip))))
private theorem c_4 : checkTwoVarTree true (278528) (835584) (16384) (16384) (32768) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,10⟩ ⟨200,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,-10⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨128,-12⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨140,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,11⟩ ⟨142,-2⟩ ⟨0,0⟩ 6)))) (.splitY3 (.leaf ⟨5,8⟩ ⟨184,-56⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨3,12⟩ ⟨212,-16⟩ ⟨0,0⟩ 6) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_5 : checkTwoVarTree true (311296) (835584) (16384) (16384) (32768) (884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (294912) (835584) (32768) (16384) (32768) (884736) (32768) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨4,13⟩ ⟨176,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨176,-32⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,2⟩ ⟨32,7⟩ ⟨0,0⟩ 3)))
private theorem c_7 : checkTwoVarTree true (294912) (835584) (32768) (16384) (81920) (868352) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨4,13⟩ ⟨176,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨160,-32⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leaf ⟨0,1⟩ ⟨16,4⟩ ⟨0,0⟩ 3)))
private theorem c_8 : checkTwoVarTree true (294912) (835584) (32768) (16384) (114688) (868352) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (294912) (835584) (32768) (16384) (98304) (868352) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,12⟩ ⟨176,0⟩ ⟨35,-8⟩ 7) (.leaf ⟨-1,12⟩ ⟨9,2⟩ ⟨64,-2⟩ 4)) (.leaf ⟨-1,24⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨3,12⟩ ⟨200,0⟩ ⟨0,0⟩ 5) (.leaf ⟨3,9⟩ ⟨184,-8⟩ ⟨15,-4⟩ 2))) (.splitX2 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨38,9⟩ ⟨2,0⟩ 3)) (.splitY3 (.splitY2 .skip (.leaf ⟨3,12⟩ ⟨152,8⟩ ⟨47,-10⟩ 3)) .skip))))
private theorem c_10 : checkTwoVarTree true (294912) (835584) (32768) (16384) (81920) (901120) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitX3 (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 6))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,24⟩ ⟨61,11⟩ ⟨128,-8⟩ 5) .skip) (.splitY3 (.leaf ⟨0,6⟩ ⟨0,0⟩ ⟨43,-3⟩ 4) .skip))))
private theorem c_11 : checkTwoVarTree true (294912) (835584) (32768) (16384) (114688) (901120) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (294912) (835584) (32768) (16384) (98304) (901120) (32768) (16384) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (294912) (835584) (32768) (16384) (98304) (884736) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (294912) (835584) (32768) (16384) (65536) (884736) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_6 c_13
private def t_15 : TwoVarTree := .splitY2 t_3 t_14
private theorem c_15 : checkTwoVarTree true (294912) (819200) (32768) (32768) (65536) (884736) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_3 c_14
private def t_16 : TwoVarTree := .splitY3 t_0 t_15
private theorem c_16 : checkTwoVarTree true (294912) (819200) (32768) (32768) (65536) (851968) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_0 c_15
private def t_17 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,5⟩ ⟨16,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,14⟩ ⟨64,4⟩ ⟨0,0⟩ 2)))
private theorem c_17 : checkTwoVarTree true (360448) (802816) (32768) (16384) (65536) (819200) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨6,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_18 : checkTwoVarTree true (344064) (794624) (16384) (8192) (32768) (884736) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨96,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨3,11⟩ ⟨88,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨112,-16⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨2,11⟩ ⟨108,-4⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨3,11⟩ ⟨96,-10⟩ ⟨0,0⟩ 4) (.leaf ⟨3,11⟩ ⟨124,-4⟩ ⟨0,0⟩ 3)))))
private theorem c_19 : checkTwoVarTree true (344064) (811008) (16384) (8192) (32768) (884736) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (344064) (802816) (16384) (16384) (32768) (884736) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨7,23⟩ ⟨168,-32⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨4,11⟩ ⟨80,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨96,-16⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨88,-8⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨4,11⟩ ⟨92,-4⟩ ⟨0,0⟩ 6) (.leaf ⟨4,11⟩ ⟨110,-4⟩ ⟨0,0⟩ 3)))))
private theorem c_21 : checkTwoVarTree true (376832) (794624) (16384) (8192) (32768) (884736) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨1,3⟩ ⟨42,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨112,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,11⟩ ⟨124,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨152,-8⟩ ⟨0,0⟩ 3))))
private theorem c_22 : checkTwoVarTree true (376832) (811008) (16384) (8192) (32768) (884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (376832) (802816) (16384) (16384) (32768) (884736) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (360448) (802816) (32768) (16384) (32768) (884736) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨6,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨3,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨4,9⟩ ⟨144,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨3,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨116,-12⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨3,11⟩ ⟨100,-12⟩ ⟨0,0⟩ 5) (.leaf ⟨3,11⟩ ⟨128,-12⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨132,-12⟩ ⟨0,0⟩ 4))))))
private theorem c_25 : checkTwoVarTree true (344064) (802816) (16384) (16384) (98304) (884736) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨4,11⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨136,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨112,-12⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨120,-4⟩ ⟨0,0⟩ 4)))))
private theorem c_26 : checkTwoVarTree true (376832) (794624) (16384) (8192) (98304) (884736) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.leaf ⟨3,6⟩ ⟨88,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨128,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨4,11⟩ ⟨160,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨160,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,11⟩ ⟨168,0⟩ ⟨0,0⟩ 4))))
private theorem c_27 : checkTwoVarTree true (376832) (811008) (16384) (8192) (98304) (884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (376832) (802816) (16384) (16384) (98304) (884736) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (360448) (802816) (32768) (16384) (98304) (884736) (32768) (32768) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitX3 t_24 t_29
private theorem c_30 : checkTwoVarTree true (360448) (802816) (32768) (16384) (65536) (884736) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitY3 t_17 t_30
private theorem c_31 : checkTwoVarTree true (360448) (802816) (32768) (16384) (65536) (851968) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_17 c_30
private def t_32 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨12,-127⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨5,15⟩ ⟨136,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨6,13⟩ ⟨128,-16⟩ ⟨0,0⟩ 2)))
private theorem c_32 : checkTwoVarTree true (360448) (835584) (32768) (16384) (65536) (819200) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,11⟩ ⟨200,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨146,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨1,4⟩ ⟨68,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨3,11⟩ ⟨162,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨3,12⟩ ⟨212,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨1,2⟩ ⟨40,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨38,8⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨64,6⟩ ⟨0,0⟩ 3))))
private theorem c_33 : checkTwoVarTree true (344064) (835584) (16384) (16384) (32768) (884736) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨184,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨3,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,6⟩ ⟨160,76⟩ ⟨0,0⟩ 3))
private theorem c_34 : checkTwoVarTree true (376832) (835584) (16384) (16384) (32768) (884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (360448) (835584) (32768) (16384) (32768) (884736) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨5,13⟩ ⟨192,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨180,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨3,10⟩ ⟨212,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨4,12⟩ ⟨176,0⟩ ⟨31,-9⟩ 4) (.splitX3 (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4)))))
private theorem c_36 : checkTwoVarTree true (344064) (827392) (16384) (8192) (98304) (884736) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨5,11⟩ ⟨200,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,2⟩ ⟨64,6⟩ ⟨0,0⟩ 3) (.leaf ⟨4,5⟩ ⟨176,-40⟩ ⟨7,-4⟩ 5)))
private theorem c_37 : checkTwoVarTree true (344064) (843776) (16384) (8192) (98304) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (344064) (835584) (16384) (16384) (98304) (884736) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,13⟩ ⟨184,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,1⟩ ⟨24,6⟩ ⟨0,0⟩ 4) (.leaf ⟨1,4⟩ ⟨74,18⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,8⟩ ⟨152,76⟩ ⟨0,0⟩ 4))
private theorem c_39 : checkTwoVarTree true (376832) (835584) (16384) (16384) (98304) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (360448) (835584) (32768) (16384) (98304) (884736) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX3 t_35 t_40
private theorem c_41 : checkTwoVarTree true (360448) (835584) (32768) (16384) (65536) (884736) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitY3 t_32 t_41
private theorem c_42 : checkTwoVarTree true (360448) (835584) (32768) (16384) (65536) (851968) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_32 c_41
private def t_43 : TwoVarTree := .splitY2 t_31 t_42
private theorem c_43 : checkTwoVarTree true (360448) (819200) (32768) (32768) (65536) (851968) (65536) (65536) t_43 = true := combine_splitY2 (by decide) c_31 c_42
private def t_44 : TwoVarTree := .splitX2 t_16 t_43
private theorem c_44 : checkTwoVarTree true (327680) (819200) (65536) (32768) (65536) (851968) (65536) (65536) t_44 = true := combine_splitX2 (by decide) c_16 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨2,7⟩ ⟨88,-8⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨2,7⟩ ⟨88,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨160,-16⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨2,5⟩ ⟨128,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨2,7⟩ ⟨136,0⟩ ⟨0,0⟩ 2)))
private theorem c_45 : checkTwoVarTree true (294912) (884736) (32768) (32768) (65536) (819200) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,2⟩ ⟨69,12⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨38,6⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨184,-28⟩ ⟨7,-4⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 2) (.leaf ⟨-3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 4)))
private theorem c_46 : checkTwoVarTree true (294912) (868352) (32768) (16384) (32768) (884736) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-2⟩ 3))
private theorem c_47 : checkTwoVarTree true (294912) (901120) (32768) (16384) (32768) (884736) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (294912) (884736) (32768) (32768) (32768) (884736) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨2,7⟩ ⟨120,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨7,-3⟩ 2)))
private theorem c_49 : checkTwoVarTree true (294912) (884736) (32768) (32768) (81920) (868352) (16384) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨2,7⟩ ⟨120,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 6)) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨7,-3⟩ 2)))
private theorem c_50 : checkTwoVarTree true (294912) (884736) (32768) (32768) (114688) (868352) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (294912) (884736) (32768) (32768) (98304) (868352) (32768) (16384) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 2)) (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨7,-3⟩ 2)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-3⟩ 4) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨15,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨7,-3⟩ 3)))
private theorem c_52 : checkTwoVarTree true (294912) (884736) (32768) (32768) (81920) (901120) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨7,-3⟩ 2)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-3⟩ 4)) (.leafQ3 3)))
private theorem c_53 : checkTwoVarTree true (294912) (884736) (32768) (32768) (114688) (901120) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (294912) (884736) (32768) (32768) (98304) (901120) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_51 t_54
private theorem c_55 : checkTwoVarTree true (294912) (884736) (32768) (32768) (98304) (884736) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitX3 t_48 t_55
private theorem c_56 : checkTwoVarTree true (294912) (884736) (32768) (32768) (65536) (884736) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_48 c_55
private def t_57 : TwoVarTree := .splitY3 t_45 t_56
private theorem c_57 : checkTwoVarTree true (294912) (884736) (32768) (32768) (65536) (851968) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_45 c_56
private def t_58 : TwoVarTree := (.splitX3 (.leaf ⟨5,11⟩ ⟨176,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2))
private theorem c_58 : checkTwoVarTree true (360448) (868352) (32768) (16384) (65536) (819200) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,5⟩ ⟨176,84⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨6,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨3,-1⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨11,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 3))) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 4) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-2⟩ 2))))
private theorem c_59 : checkTwoVarTree true (360448) (868352) (32768) (16384) (65536) (884736) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (360448) (868352) (32768) (16384) (65536) (851968) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY3 (.leaf ⟨5,8⟩ ⟨184,-44⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2))))
private theorem c_61 : checkTwoVarTree true (360448) (901120) (32768) (16384) (65536) (851968) (65536) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (360448) (884736) (32768) (32768) (65536) (851968) (65536) (65536) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_57 t_62
private theorem c_63 : checkTwoVarTree true (327680) (884736) (65536) (32768) (65536) (851968) (65536) (65536) t_63 = true := combine_splitX2 (by decide) c_57 c_62
private def t_64 : TwoVarTree := .splitY2 t_44 t_63
private theorem c_64 : checkTwoVarTree true (327680) (851968) (65536) (65536) (65536) (851968) (65536) (65536) t_64 = true := combine_splitY2 (by decide) c_44 c_63
private def t_65 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 2))
private theorem c_65 : checkTwoVarTree true (425984) (802816) (32768) (16384) (65536) (819200) (65536) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨112,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨3,11⟩ ⟨136,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨112,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨3,11⟩ ⟨144,16⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨3,6⟩ ⟨80,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_66 : checkTwoVarTree true (409600) (802816) (16384) (16384) (32768) (884736) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨144,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨7,10⟩ ⟨204,-16⟩ ⟨0,0⟩ 3))
private theorem c_67 : checkTwoVarTree true (442368) (802816) (16384) (16384) (32768) (884736) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (425984) (802816) (32768) (16384) (32768) (884736) (32768) (32768) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY3 (.leaf ⟨5,11⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,11⟩ ⟨112,8⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨136,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,11⟩ ⟨160,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨3,11⟩ ⟨114,0⟩ ⟨0,0⟩ 5) (.leaf ⟨4,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,11⟩ ⟨160,16⟩ ⟨0,0⟩ 4))))
private theorem c_69 : checkTwoVarTree true (409600) (794624) (16384) (8192) (98304) (884736) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.leaf ⟨3,6⟩ ⟨80,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨4,9⟩ ⟨184,8⟩ ⟨0,0⟩ 5) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_70 : checkTwoVarTree true (409600) (811008) (16384) (8192) (98304) (884736) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (409600) (802816) (16384) (16384) (98304) (884736) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨4,9⟩ ⟨160,16⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨160,16⟩ ⟨0,0⟩ 4))) (.leaf ⟨7,10⟩ ⟨192,-16⟩ ⟨0,0⟩ 4))
private theorem c_72 : checkTwoVarTree true (442368) (802816) (16384) (16384) (98304) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (425984) (802816) (32768) (16384) (98304) (884736) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX3 t_68 t_73
private theorem c_74 : checkTwoVarTree true (425984) (802816) (32768) (16384) (65536) (884736) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_68 c_73
private def t_75 : TwoVarTree := .splitY3 t_65 t_74
private theorem c_75 : checkTwoVarTree true (425984) (802816) (32768) (16384) (65536) (851968) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_65 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨6,7⟩ ⟨184,-40⟩ ⟨0,0⟩ 4) (.leaf ⟨6,5⟩ ⟨176,-64⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,5⟩ ⟨176,-64⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨6,9⟩ ⟨200,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 5)) (.leaf ⟨7,9⟩ ⟨200,-20⟩ ⟨0,0⟩ 3))))
private theorem c_76 : checkTwoVarTree true (425984) (835584) (32768) (16384) (65536) (851968) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (425984) (819200) (32768) (32768) (65536) (851968) (65536) (65536) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨7,12⟩ ⟨96,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨7,12⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨7,10⟩ ⟨184,-8⟩ ⟨0,0⟩ 6) (.leaf ⟨2,3⟩ ⟨48,-4⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨7,12⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,12⟩ ⟨192,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,3⟩ ⟨44,0⟩ ⟨0,0⟩ 3))))
private theorem c_78 : checkTwoVarTree true (491520) (802816) (32768) (16384) (65536) (851968) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,9⟩ ⟨200,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨6,7⟩ ⟨200,-20⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨7,11⟩ ⟨200,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,11⟩ ⟨200,-8⟩ ⟨0,0⟩ 2))))
private theorem c_79 : checkTwoVarTree true (491520) (835584) (32768) (16384) (65536) (851968) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (491520) (819200) (32768) (32768) (65536) (851968) (65536) (65536) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX2 t_77 t_80
private theorem c_81 : checkTwoVarTree true (458752) (819200) (65536) (32768) (65536) (851968) (65536) (65536) t_81 = true := combine_splitX2 (by decide) c_77 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,13⟩ ⟨184,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨5,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨2,-1⟩ 2)))) (.splitY3 (.leaf ⟨3,7⟩ ⟨136,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 2))))
private theorem c_82 : checkTwoVarTree true (425984) (884736) (32768) (32768) (65536) (851968) (65536) (65536) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨4,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 3)))
private theorem c_83 : checkTwoVarTree true (491520) (884736) (32768) (32768) (65536) (851968) (65536) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (458752) (884736) (65536) (32768) (65536) (851968) (65536) (65536) t_84 = true := combine_splitX2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (458752) (851968) (65536) (65536) (65536) (851968) (65536) (65536) t_85 = true := combine_splitY2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitX2 t_64 t_85
private theorem c_86 : checkTwoVarTree true (393216) (851968) (131072) (65536) (65536) (851968) (65536) (65536) t_86 = true := combine_splitX2 (by decide) c_64 c_85

def s3_tree_331 : TwoVarTree := t_86
theorem s3_cert_331 : checkTwoVarTree true (393216) (851968) (131072) (65536) (65536) (851968) (65536) (65536) s3_tree_331 = true := c_86

end DualSmale
