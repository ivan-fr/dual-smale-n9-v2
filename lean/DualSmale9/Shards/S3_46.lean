import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨15,86⟩ ⟨0,0⟩ ⟨128,12⟩ 4) (.leaf ⟨4,17⟩ ⟨0,0⟩ ⟨27,-5⟩ 6)) (.splitY3 (.leaf ⟨15,90⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨10,17⟩ ⟨1,0⟩ ⟨144,-4⟩ 3) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨146,-2⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨142,-2⟩ 3) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨152,0⟩ 3))))))
private theorem c_0 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (557056) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨13,90⟩ ⟨0,0⟩ ⟨128,2⟩ 4) (.leaf ⟨29,89⟩ ⟨0,0⟩ ⟨128,0⟩ 3))
private theorem c_1 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (540672) (802816) (16384) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨17,90⟩ ⟨0,0⟩ ⟨128,0⟩ 3)
private theorem c_2 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (573440) (794624) (16384) (8192) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨8,14⟩ ⟨1,0⟩ ⟨152,0⟩ 3) (.leaf ⟨12,16⟩ ⟨1,0⟩ ⟨164,0⟩ 3)) (.splitX3 (.leaf ⟨9,22⟩ ⟨1,0⟩ ⟨162,16⟩ 3) (.leaf ⟨14,24⟩ ⟨1,0⟩ ⟨192,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨12,20⟩ ⟨1,0⟩ ⟨170,-6⟩ 3) (.leaf ⟨6,12⟩ ⟨1,0⟩ ⟨154,16⟩ 3)) (.splitX3 (.leaf ⟨9,20⟩ ⟨1,0⟩ ⟨168,16⟩ 3) (.leaf ⟨11,22⟩ ⟨1,0⟩ ⟨188,12⟩ 3))))
private theorem c_3 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (573440) (811008) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (573440) (802816) (16384) (16384) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (557056) (802816) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (557056) (802816) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨31,87⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨18,43⟩ ⟨0,1⟩ ⟨152,0⟩ 6)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨13,30⟩ ⟨0,0⟩ ⟨60,-12⟩ 5)) (.splitX2 .skip (.leaf ⟨5,30⟩ ⟨0,0⟩ ⟨56,-8⟩ 5))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨148,0⟩ 3) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨154,4⟩ 3))) (.splitX2 .skip (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨152,0⟩ 5)))))
private theorem c_7 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (557056) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.leaf ⟨16,87⟩ ⟨0,0⟩ ⟨144,8⟩ 6) (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨3,-64⟩ 4) (.splitX2 (.leaf ⟨7,14⟩ ⟨1,0⟩ ⟨154,2⟩ 5) (.leaf ⟨7,16⟩ ⟨1,0⟩ ⟨158,16⟩ 5))))
private theorem c_8 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (540672) (802816) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨39,60⟩ ⟨0,0⟩ ⟨128,-36⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 3)) (.splitX2 (.leaf ⟨11,60⟩ ⟨0,0⟩ ⟨118,-10⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_9 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (573440) (802816) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (557056) (802816) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (557056) (802816) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (802816) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitY3 (.leaf ⟨16,44⟩ ⟨0,1⟩ ⟨184,16⟩ 5) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,0⟩ 3) (.leaf ⟨7,13⟩ ⟨1,0⟩ ⟨156,0⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5))))
private theorem c_13 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (540672) (835584) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨144,0⟩ 3) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨154,0⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨158,-6⟩ 2) (.leaf ⟨6,12⟩ ⟨1,0⟩ ⟨146,16⟩ 3)))) (.leaf ⟨13,37⟩ ⟨0,1⟩ ⟨216,30⟩ 6))
private theorem c_14 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (573440) (835584) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (557056) (835584) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨17,60⟩ ⟨0,1⟩ ⟨214,20⟩ 5) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨7,13⟩ ⟨1,0⟩ ⟨164,8⟩ 3) (.leaf ⟨7,12⟩ ⟨1,0⟩ ⟨162,8⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_16 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (540672) (835584) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨152,8⟩ 3) (.leaf ⟨6,10⟩ ⟨1,0⟩ ⟨152,16⟩ 3)) (.splitX3 (.leaf ⟨8,18⟩ ⟨1,0⟩ ⟨170,16⟩ 3) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_17 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (573440) (835584) (16384) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (557056) (835584) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (557056) (835584) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨148,0⟩ 7)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨164,-8⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)))
private theorem c_20 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (557056) (835584) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_21 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (557056) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (557056) (835584) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (835584) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY3 t_12 t_23
private theorem c_24 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (819200) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_12 c_23
private def t_25 : TwoVarTree := (.splitY3 (.leaf ⟨19,47⟩ ⟨0,1⟩ ⟨218,40⟩ 4) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨144,0⟩ 3) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨144,0⟩ 3))) (.splitX2 .skip (.leaf ⟨17,62⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_25 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (606208) (802816) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨19,20⟩ ⟨1,0⟩ ⟨178,-40⟩ 5)) (.splitX2 .skip (.splitX3 (.leaf ⟨11,18⟩ ⟨1,0⟩ ⟨160,-2⟩ 3) (.leaf ⟨9,12⟩ ⟨1,0⟩ ⟨160,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨14,21⟩ ⟨1,0⟩ ⟨192,-24⟩ 3) (.leaf ⟨9,12⟩ ⟨1,0⟩ ⟨160,0⟩ 3))) (.splitX2 .skip (.leaf ⟨7,21⟩ ⟨1,0⟩ ⟨172,4⟩ 6))))
private theorem c_26 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (638976) (802816) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (622592) (802816) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨14,18⟩ ⟨1,0⟩ ⟨170,-20⟩ 3) (.leaf ⟨12,18⟩ ⟨1,0⟩ ⟨150,0⟩ 3)) (.splitX3 (.leaf ⟨15,24⟩ ⟨1,0⟩ ⟨168,0⟩ 3) (.leaf ⟨15,24⟩ ⟨1,0⟩ ⟨176,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨12,24⟩ ⟨1,0⟩ ⟨174,0⟩ 3) (.leaf ⟨8,14⟩ ⟨1,0⟩ ⟨164,0⟩ 3)) (.splitX3 (.leaf ⟨15,24⟩ ⟨1,0⟩ ⟨188,0⟩ 3) (.leaf ⟨16,24⟩ ⟨1,0⟩ ⟨192,0⟩ 3))))
private theorem c_28 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (606208) (794624) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨8,14⟩ ⟨1,0⟩ ⟨168,0⟩ 3) (.leaf ⟨10,14⟩ ⟨1,0⟩ ⟨178,-8⟩ 3)) .skip) (.splitX2 (.leaf ⟨17,62⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_29 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (606208) (811008) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (606208) (802816) (16384) (16384) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨12,17⟩ ⟨1,0⟩ ⟨158,0⟩ 3) (.leaf ⟨11,19⟩ ⟨1,0⟩ ⟨150,16⟩ 4)) .skip) (.splitX2 (.leaf ⟨17,20⟩ ⟨1,0⟩ ⟨188,-16⟩ 6) (.splitX3 (.leaf ⟨16,24⟩ ⟨1,0⟩ ⟨194,6⟩ 3) .skip))) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨14,21⟩ ⟨1,0⟩ ⟨184,-4⟩ 3) (.leaf ⟨11,15⟩ ⟨1,0⟩ ⟨184,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨15,21⟩ ⟨1,0⟩ ⟨210,-16⟩ 4) .skip)))
private theorem c_31 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (638976) (802816) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (622592) (802816) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_27 t_32
private theorem c_33 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (622592) (802816) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_27 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨19,60⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨19,61⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY2 (.splitX2 .skip (.leaf ⟨13,16⟩ ⟨1,0⟩ ⟨188,-20⟩ 5)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨10,18⟩ ⟨1,0⟩ ⟨166,0⟩ 5)) (.splitX2 .skip (.leaf ⟨8,13⟩ ⟨1,0⟩ ⟨146,18⟩ 7))) (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))))
private theorem c_34 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (622592) (802816) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨5,15⟩ ⟨0,0⟩ ⟨32,0⟩ 8) (.leaf ⟨10,27⟩ ⟨1,0⟩ ⟨186,14⟩ 8)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))
private theorem c_35 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (606208) (802816) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨12,19⟩ ⟨1,0⟩ ⟨184,0⟩ 5) (.leaf ⟨17,24⟩ ⟨1,0⟩ ⟨218,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))
private theorem c_36 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (638976) (802816) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (622592) (802816) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX2 t_34 t_37
private theorem c_38 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (622592) (802816) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitY2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (802816) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨10,16⟩ ⟨1,0⟩ ⟨170,0⟩ 3) (.leaf ⟨6,12⟩ ⟨1,0⟩ ⟨180,0⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨5,8⟩ ⟨1,0⟩ ⟨212,32⟩ 3)))
private theorem c_40 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (622592) (835584) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨11,19⟩ ⟨1,0⟩ ⟨186,6⟩ 3) (.leaf ⟨10,19⟩ ⟨1,0⟩ ⟨192,8⟩ 3)) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))) (.splitY3 (.splitY2 .skip (.leaf ⟨8,16⟩ ⟨1,0⟩ ⟨200,40⟩ 5)) .skip))
private theorem c_41 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (622592) (835584) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (622592) (835584) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨9,12⟩ ⟨1,0⟩ ⟨180,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))
private theorem c_43 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (622592) (835584) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨218,82⟩ 3)))
private theorem c_44 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (622592) (835584) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (622592) (835584) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (835584) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitY3 t_39 t_46
private theorem c_47 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (819200) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_39 c_46
private def t_48 : TwoVarTree := .splitX3 t_24 t_47
private theorem c_48 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (589824) (819200) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_24 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨116,4⟩ ⟨0,0⟩ ⟨35,-160⟩ 4) (.leaf ⟨31,89⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨19,90⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)) .skip)
private theorem c_49 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (557056) (802816) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.leaf ⟨-5,44⟩ ⟨0,0⟩ ⟨68,24⟩ 7) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-128⟩ 4) (.splitX2 (.leaf ⟨7,20⟩ ⟨1,0⟩ ⟨184,16⟩ 5) (.leaf ⟨15,24⟩ ⟨1,0⟩ ⟨210,8⟩ 4))))
private theorem c_50 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (540672) (802816) (16384) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) .skip) (.splitX2 (.leaf ⟨15,26⟩ ⟨1,0⟩ ⟨204,0⟩ 4) (.leaf ⟨10,31⟩ ⟨1,0⟩ ⟨210,32⟩ 6))) (.splitY2 (.splitX2 (.leaf ⟨15,24⟩ ⟨1,0⟩ ⟨208,4⟩ 5) .skip) (.splitX2 (.leaf ⟨7,19⟩ ⟨1,0⟩ ⟨188,32⟩ 6) .skip)))
private theorem c_51 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (573440) (802816) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-884736) (360448) (32768) (32768) (557056) (802816) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree true (-819200) (360448) (32768) (32768) (557056) (802816) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (557056) (802816) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY2 t_49 t_54
private theorem c_55 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (557056) (802816) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) .skip)) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨7,20⟩ ⟨1,0⟩ ⟨176,32⟩ 6) .skip) (.splitX2 (.leaf ⟨7,20⟩ ⟨1,0⟩ ⟨192,32⟩ 5) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨3,16⟩ ⟨1,0⟩ ⟨200,52⟩ 6) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨3,19⟩ ⟨1,0⟩ ⟨190,48⟩ 5) .skip)) .skip)) .skip))
private theorem c_56 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (557056) (835584) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (557056) (819200) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨16,27⟩ ⟨1,0⟩ ⟨212,8⟩ 6) .skip) (.leaf ⟨21,61⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitY2 .skip (.leaf ⟨15,24⟩ ⟨1,0⟩ ⟨218,8⟩ 4))) .skip) .skip)) .skip)
private theorem c_58 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (622592) (819200) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (589824) (819200) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_48 t_59
private theorem c_60 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (589824) (819200) (65536) (32768) t_60 = true := combine_splitX2 (by decide) c_48 c_59
private def t_61 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-128⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨8,19⟩ ⟨1,0⟩ ⟨172,16⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))))
private theorem c_61 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (557056) (802816) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨21,59⟩ ⟨0,0⟩ ⟨120,-24⟩ 5) (.leaf ⟨5,59⟩ ⟨0,0⟩ ⟨120,0⟩ 5)) (.leaf ⟨19,61⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨11,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨188,0⟩ 6))))
private theorem c_62 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (557056) (802816) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (557056) (802816) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨9,14⟩ ⟨1,0⟩ ⟨204,-20⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨208,16⟩ 5) (.splitX2 (.leaf ⟨0,4⟩ ⟨1,0⟩ ⟨190,32⟩ 4) (.leafQ3 4))))))
private theorem c_64 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (557056) (835584) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .skip
private theorem c_65 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (557056) (835584) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨170,28⟩ 5) (.splitX2 .skip (.splitX3 (.leaf ⟨3,4⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨132,0⟩ 3) (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨136,0⟩ 3))) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨140,0⟩ 7))))
private theorem c_66 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (540672) (835584) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨140,0⟩ 4))) (.splitX2 .skip (.leafQ3 4))) (.splitY2 (.leafQ3 5) (.leaf ⟨4,9⟩ ⟨1,0⟩ ⟨154,24⟩ 3)))
private theorem c_67 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (573440) (835584) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (557056) (835584) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (557056) (835584) (32768) (16384) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitY2 t_64 t_69
private theorem c_70 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (557056) (835584) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_64 c_69
private def t_71 : TwoVarTree := .splitY3 t_63 t_70
private theorem c_71 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (557056) (819200) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_63 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨12,13⟩ ⟨1,0⟩ ⟨206,-22⟩ 5) (.leaf ⟨8,12⟩ ⟨1,0⟩ ⟨204,12⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨7,10⟩ ⟨1,0⟩ ⟨218,14⟩ 4)))))
private theorem c_72 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (622592) (802816) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨4,11⟩ ⟨1,0⟩ ⟨208,56⟩ 4)) (.splitY3 (.leaf ⟨4,11⟩ ⟨1,0⟩ ⟨218,66⟩ 3) (.leaf ⟨1,3⟩ ⟨0,0⟩ ⟨17,0⟩ 3)))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,6⟩ ⟨1,0⟩ ⟨182,52⟩ 7) (.leafQ3 3)) (.leafQ3 4))))
private theorem c_73 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (622592) (835584) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (622592) (819200) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX3 t_71 t_74
private theorem c_75 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (589824) (819200) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-127⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.splitX2 (.leaf ⟨5,18⟩ ⟨1,0⟩ ⟨180,34⟩ 4) (.leaf ⟨5,15⟩ ⟨0,0⟩ ⟨32,0⟩ 5))))
private theorem c_76 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (540672) (802816) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨15,23⟩ ⟨1,0⟩ ⟨212,16⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.leaf ⟨9,64⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨6,19⟩ ⟨1,0⟩ ⟨198,44⟩ 6)))
private theorem c_77 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (573440) (802816) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (557056) (802816) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨5,15⟩ ⟨0,0⟩ ⟨32,0⟩ 5) .skip))) (.splitY3 (.splitY2 .skip (.leaf ⟨13,62⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) .skip))
private theorem c_79 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (557056) (802816) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (557056) (802816) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨7,20⟩ ⟨1,0⟩ ⟨180,16⟩ 4) (.leaf ⟨22,59⟩ ⟨0,0⟩ ⟨128,-14⟩ 4)) (.leaf ⟨22,59⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitY3 (.leaf ⟨12,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.leaf ⟨6,17⟩ ⟨1,0⟩ ⟨196,46⟩ 5) (.leaf ⟨6,15⟩ ⟨1,0⟩ ⟨202,40⟩ 4))))
private theorem c_81 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (557056) (802816) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨22,59⟩ ⟨0,0⟩ ⟨128,-14⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 8)) (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leaf ⟨21,61⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4))) (.splitY3 (.leaf ⟨13,63⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨7,23⟩ ⟨1,0⟩ ⟨218,46⟩ 3)))
private theorem c_82 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (557056) (802816) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (557056) (802816) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_80 t_83
private theorem c_84 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (802816) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨7,18⟩ ⟨1,0⟩ ⟨202,32⟩ 5) (.leaf ⟨9,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitX2 (.leaf ⟨17,62⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨9,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) (.leaf ⟨7,18⟩ ⟨1,0⟩ ⟨218,26⟩ 5))
private theorem c_85 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (540672) (835584) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨3,21⟩ ⟨1,0⟩ ⟨200,60⟩ 8) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨142,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨132,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨172,0⟩ 3) .skip))) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7) .skip) .skip) (.splitX2 (.leafQ3 5) .skip)))
private theorem c_86 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (573440) (835584) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (557056) (835584) (32768) (16384) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .skip
private theorem c_88 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (557056) (835584) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (557056) (835584) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY3 (.leaf ⟨3,13⟩ ⟨1,0⟩ ⟨154,42⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨9,15⟩ ⟨1,0⟩ ⟨218,0⟩ 3)) (.splitX2 (.leaf ⟨1,1⟩ ⟨1,-1⟩ ⟨170,0⟩ 6) (.leaf ⟨2,10⟩ ⟨1,-1⟩ ⟨194,16⟩ 5))))
private theorem c_90 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (540672) (835584) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨152,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨168,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 8) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)))
private theorem c_91 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (573440) (835584) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (557056) (835584) (32768) (16384) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨11,22⟩ ⟨1,0⟩ ⟨218,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3)) .skip))
private theorem c_93 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (557056) (835584) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (557056) (835584) (32768) (16384) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_89 t_94
private theorem c_95 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (835584) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitY3 t_84 t_95
private theorem c_96 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (819200) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_84 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨15,23⟩ ⟨1,0⟩ ⟨218,10⟩ 4) (.leaf ⟨13,21⟩ ⟨1,0⟩ ⟨218,14⟩ 4)) (.splitY2 (.leaf ⟨9,22⟩ ⟨1,0⟩ ⟨218,42⟩ 6) (.leaf ⟨11,18⟩ ⟨1,0⟩ ⟨218,26⟩ 4))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨8,19⟩ ⟨1,0⟩ ⟨186,56⟩ 5) .skip) (.splitX2 (.leaf ⟨8,19⟩ ⟨1,0⟩ ⟨208,56⟩ 4) .skip)) (.splitY2 .skip (.leafQ3 4)))) .skip)
private theorem c_97 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (622592) (802816) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨13,18⟩ ⟨1,0⟩ ⟨218,-6⟩ 4) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 5)) (.leafQ3 5))) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leaf ⟨7,14⟩ ⟨1,0⟩ ⟨218,58⟩ 4)))
private theorem c_98 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (622592) (802816) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨13,22⟩ ⟨1,0⟩ ⟨218,20⟩ 3) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3))) .skip)
private theorem c_99 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (622592) (802816) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (622592) (802816) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (802816) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨3,16⟩ ⟨1,0⟩ ⟨204,68⟩ 4) .skip) (.splitX2 (.leafQ3 4) .skip)) (.leaf ⟨3,17⟩ ⟨1,0⟩ ⟨218,90⟩ 4)) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,14⟩ ⟨1,0⟩ ⟨218,74⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5)) .skip))
private theorem c_102 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (835584) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (819200) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX3 t_96 t_103
private theorem c_104 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (589824) (819200) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_96 c_103
private def t_105 : TwoVarTree := .splitX2 t_75 t_104
private theorem c_105 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (589824) (819200) (65536) (32768) t_105 = true := combine_splitX2 (by decide) c_75 c_104
private def t_106 : TwoVarTree := .splitY2 t_60 t_105
private theorem c_106 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (589824) (819200) (65536) (32768) t_106 = true := combine_splitY2 (by decide) c_60 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨12,39⟩ ⟨0,1⟩ ⟨218,12⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))
private theorem c_107 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (557056) (868352) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨4,12⟩ ⟨1,0⟩ ⟨188,8⟩ 6) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))
private theorem c_108 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (557056) (868352) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (557056) (868352) (32768) (16384) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨2,7⟩ ⟨1,0⟩ ⟨212,84⟩ 5))))
private theorem c_110 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (557056) (868352) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (868352) (32768) (16384) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨6,13⟩ ⟨1,0⟩ ⟨218,22⟩ 3) .skip) .skip))
private theorem c_112 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (557056) (901120) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨188,32⟩ 4) (.leaf ⟨4,12⟩ ⟨0,0⟩ ⟨69,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨218,74⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨3,8⟩ ⟨1,0⟩ ⟨204,68⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.leaf ⟨1,4⟩ ⟨1,0⟩ ⟨218,90⟩ 3)))
private theorem c_113 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (557056) (901120) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (901120) (32768) (16384) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY3 t_111 t_114
private theorem c_115 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (884736) (32768) (32768) t_115 = true := combine_splitY3 (by decide) c_111 c_114
private def t_116 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) .skip) (.splitX3 (.splitY3 (.leaf ⟨2,5⟩ ⟨1,0⟩ ⟨216,48⟩ 6) .skip) .skip)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 2) .skip) (.splitX3 (.splitY3 (.leaf ⟨4,8⟩ ⟨1,0⟩ ⟨218,58⟩ 3) .skip) .skip))) .skip)
private theorem c_116 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (884736) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX3 t_115 t_116
private theorem c_117 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (589824) (884736) (65536) (32768) t_117 = true := combine_splitX3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .skip
private theorem c_118 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (589824) (884736) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (589824) (884736) (65536) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7) (.splitY2 (.splitX2 (.leaf ⟨2,8⟩ ⟨1,0⟩ ⟨178,48⟩ 3) (.leafQ3 4)) (.leaf ⟨3,9⟩ ⟨1,0⟩ ⟨194,48⟩ 3))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨182,48⟩ 4) (.leafQ3 4)) (.leaf ⟨3,8⟩ ⟨1,0⟩ ⟨218,34⟩ 4)) (.leafQ3 4))))
private theorem c_120 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (557056) (868352) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) (.leafQ3 3)) (.leaf ⟨3,7⟩ ⟨1,0⟩ ⟨184,56⟩ 4)) (.leaf ⟨5,7⟩ ⟨1,0⟩ ⟨218,-2⟩ 5)))
private theorem c_121 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (557056) (868352) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (557056) (868352) (32768) (16384) t_122 = true := combine_splitY2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,6⟩ ⟨1,0⟩ ⟨216,76⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨194,32⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨4,6⟩ ⟨1,0⟩ ⟨218,24⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 2))))
private theorem c_123 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (557056) (901120) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY3 t_122 t_123
private theorem c_124 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (557056) (884736) (32768) (32768) t_124 = true := combine_splitY3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨10,23⟩ ⟨0,0⟩ ⟨122,-12⟩ 5) .skip) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨4,10⟩ ⟨1,0⟩ ⟨218,50⟩ 3) .skip))) .skip)
private theorem c_125 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (622592) (884736) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX3 t_124 t_125
private theorem c_126 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (589824) (884736) (65536) (32768) t_126 = true := combine_splitX3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨146,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨150,0⟩ 4)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) .skip)) (.splitY2 .skip (.leaf ⟨0,9⟩ ⟨1,0⟩ ⟨214,84⟩ 4))) (.splitY3 (.splitY2 .skip (.leaf ⟨3,14⟩ ⟨1,0⟩ ⟨218,74⟩ 3)) .skip)) .skip)
private theorem c_127 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (557056) (868352) (32768) (16384) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨0,9⟩ ⟨1,0⟩ ⟨202,70⟩ 3)) (.leaf ⟨0,7⟩ ⟨1,0⟩ ⟨214,80⟩ 4)) (.leaf ⟨3,7⟩ ⟨1,0⟩ ⟨218,34⟩ 4)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) .skip) .skip))
private theorem c_128 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (557056) (868352) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (868352) (32768) (16384) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨218,58⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨216,90⟩ 5)) .skip))
private theorem c_130 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (901120) (32768) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY3 t_129 t_130
private theorem c_131 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (884736) (32768) (32768) t_131 = true := combine_splitY3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) .skip) .skip)) .skip)
private theorem c_132 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (884736) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (589824) (884736) (65536) (32768) t_133 = true := combine_splitX3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX2 t_126 t_133
private theorem c_134 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (589824) (884736) (65536) (32768) t_134 = true := combine_splitX2 (by decide) c_126 c_133
private def t_135 : TwoVarTree := .splitY2 t_119 t_134
private theorem c_135 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (589824) (884736) (65536) (32768) t_135 = true := combine_splitY2 (by decide) c_119 c_134
private def t_136 : TwoVarTree := .splitY3 t_106 t_135
private theorem c_136 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (589824) (851968) (65536) (65536) t_136 = true := combine_splitY3 (by decide) c_106 c_135
private def t_137 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨5,20⟩ ⟨0,0⟩ ⟨56,0⟩ 5)) (.splitX2 .skip (.leaf ⟨9,17⟩ ⟨1,0⟩ ⟨166,20⟩ 6))) (.leaf ⟨7,12⟩ ⟨1,0⟩ ⟨188,16⟩ 4)) (.leaf ⟨7,11⟩ ⟨0,0⟩ ⟨62,-2⟩ 5)) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨11,40⟩ ⟨0,0⟩ ⟨116,2⟩ 6) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) .skip) .skip))
private theorem c_137 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (688128) (802816) (32768) (16384) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨12,13⟩ ⟨1,0⟩ ⟨196,0⟩ 6) (.leaf ⟨7,12⟩ ⟨1,0⟩ ⟨212,32⟩ 3)) (.leaf ⟨3,6⟩ ⟨1,0⟩ ⟨214,70⟩ 6)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.leaf ⟨7,14⟩ ⟨1,0⟩ ⟨218,58⟩ 3)) (.leaf ⟨7,17⟩ ⟨1,0⟩ ⟨218,82⟩ 4)))
private theorem c_138 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (688128) (802816) (32768) (16384) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitY2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (802816) (32768) (16384) t_139 = true := combine_splitY2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := .skip
private theorem c_140 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (835584) (32768) (16384) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitY3 t_139 t_140
private theorem c_141 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (688128) (819200) (32768) (32768) t_141 = true := combine_splitY3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .skip
private theorem c_142 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (753664) (819200) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX3 t_141 t_142
private theorem c_143 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (720896) (819200) (65536) (32768) t_143 = true := combine_splitX3 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .skip
private theorem c_144 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (720896) (819200) (65536) (32768) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitX2 t_143 t_144
private theorem c_145 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (720896) (819200) (65536) (32768) t_145 = true := combine_splitX2 (by decide) c_143 c_144
private def t_146 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨6,17⟩ ⟨1,0⟩ ⟨216,56⟩ 5) (.leaf ⟨11,22⟩ ⟨0,0⟩ ⟨116,-2⟩ 4)) (.leaf ⟨7,11⟩ ⟨0,0⟩ ⟨80,-2⟩ 4))) (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7)))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨10,23⟩ ⟨1,0⟩ ⟨218,42⟩ 3) .skip) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leaf ⟨7,11⟩ ⟨0,0⟩ ⟨96,0⟩ 4)) .skip)) .skip) .skip))
private theorem c_146 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (720896) (819200) (65536) (32768) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := .splitY2 t_145 t_146
private theorem c_147 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (819200) (65536) (32768) t_147 = true := combine_splitY2 (by decide) c_145 c_146
private def t_148 : TwoVarTree := .skip
private theorem c_148 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (884736) (65536) (32768) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitY3 t_147 t_148
private theorem c_149 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (720896) (851968) (65536) (65536) t_149 = true := combine_splitY3 (by decide) c_147 c_148
private def t_150 : TwoVarTree := .splitX3 t_136 t_149
private theorem c_150 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (655360) (851968) (131072) (65536) t_150 = true := combine_splitX3 (by decide) c_136 c_149
private def t_151 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip) .skip) .skip)) .skip) .skip) .skip)) .skip) .skip)
private theorem c_151 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (655360) (851968) (131072) (65536) t_151 = true := by decide +kernel
private def t_152 : TwoVarTree := .splitX2 t_150 t_151
private theorem c_152 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (655360) (851968) (131072) (65536) t_152 = true := combine_splitX2 (by decide) c_150 c_151

def s3_tree_46 : TwoVarTree := t_152
theorem s3_cert_46 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (655360) (851968) (131072) (65536) s3_tree_46 = true := c_152

end DualSmale
