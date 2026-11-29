import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,15⟩ ⟨128,0⟩ ⟨1,0⟩ 5)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,17⟩ ⟨128,0⟩ ⟨1,0⟩ 6))))) (.splitY2 (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨30,87⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_1 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-950272) (278528) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨10,65⟩ ⟨192,32⟩ ⟨0,1⟩ 4) (.splitY2 (.leaf ⟨20,63⟩ ⟨200,22⟩ ⟨0,1⟩ 2) (.leaf ⟨16,34⟩ ⟨156,-24⟩ ⟨1,0⟩ 4))) (.leaf ⟨27,74⟩ ⟨128,-12⟩ ⟨0,0⟩ 4))
private theorem c_2 : checkTwoVarTree true (573440) (794624) (16384) (8192) (-950272) (278528) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,83⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨16,18⟩ ⟨152,-32⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨12,19⟩ ⟨136,-10⟩ ⟨1,0⟩ 3) (.leaf ⟨12,16⟩ ⟨164,-16⟩ ⟨1,0⟩ 3))) (.leaf ⟨8,24⟩ ⟨188,16⟩ ⟨1,0⟩ 4))
private theorem c_3 : checkTwoVarTree true (573440) (811008) (16384) (8192) (-950272) (278528) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-950272) (278528) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-950272) (278528) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,22⟩ ⟨120,-4⟩ ⟨1,0⟩ 4))) .skip) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨10,18⟩ ⟨148,4⟩ ⟨1,0⟩ 3)) (.leaf ⟨17,54⟩ ⟨182,2⟩ ⟨0,1⟩ 3))) (.leaf ⟨9,57⟩ ⟨216,38⟩ ⟨0,1⟩ 3))))
private theorem c_6 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-966656) (311296) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨104,-8⟩ ⟨5,-144⟩ ⟨0,0⟩ 5)) (.leaf ⟨64,0⟩ ⟨5,-64⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨10,20⟩ ⟨132,0⟩ ⟨1,0⟩ 7) (.leaf ⟨11,22⟩ ⟨154,0⟩ ⟨1,0⟩ 4))) (.splitY2 (.leaf ⟨17,88⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_7 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-933888) (311296) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-950272) (311296) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-950272) (294912) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX3 t_0 t_9
private theorem c_10 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-983040) (294912) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-1015808) (360448) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,48⟩ ⟨196,36⟩ ⟨0,1⟩ 3))) .skip))
private theorem c_12 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-966656) (344064) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨-3,71⟩ ⟨184,32⟩ ⟨0,1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨9,19⟩ ⟨124,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨7,22⟩ ⟨136,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,20⟩ ⟨138,8⟩ ⟨1,0⟩ 7)))
private theorem c_13 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-933888) (344064) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨10,27⟩ ⟨142,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨11,21⟩ ⟨150,-2⟩ ⟨1,0⟩ 3)) (.leaf ⟨13,25⟩ ⟨176,-12⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨7,20⟩ ⟨152,16⟩ ⟨1,0⟩ 4) (.leaf ⟨11,20⟩ ⟨192,0⟩ ⟨1,0⟩ 3)))
private theorem c_14 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-933888) (344064) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-933888) (344064) (16384) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX3 t_12 t_15
private theorem c_16 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-950272) (344064) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,18⟩ ⟨136,4⟩ ⟨1,0⟩ 3)))) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨7,19⟩ ⟨138,8⟩ ⟨1,0⟩ 4) .skip)) (.splitY2 (.leaf ⟨8,24⟩ ⟨142,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨8,23⟩ ⟨164,0⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨9,18⟩ ⟨152,0⟩ ⟨1,0⟩ 5) (.leaf ⟨8,19⟩ ⟨172,8⟩ ⟨1,0⟩ 3)))))
private theorem c_17 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-950272) (376832) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-950272) (360448) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_11 t_18
private theorem c_19 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-983040) (360448) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_11 c_18
private def t_20 : TwoVarTree := .splitY3 t_10 t_19
private theorem c_20 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-983040) (327680) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_10 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨0,56⟩ ⟨204,16⟩ ⟨0,1⟩ 4))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨5,41⟩ ⟨212,68⟩ ⟨0,1⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨4,9⟩ ⟨132,-10⟩ ⟨1,0⟩ 4) (.leaf ⟨4,8⟩ ⟨132,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨8,12⟩ ⟨148,0⟩ ⟨1,0⟩ 4))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨10,12⟩ ⟨168,-16⟩ ⟨1,0⟩ 3))))))
private theorem c_21 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-1015808) (294912) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨15,16⟩ ⟨128,-32⟩ ⟨1,0⟩ 4) (.leaf ⟨6,21⟩ ⟨126,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨15,60⟩ ⟨204,12⟩ ⟨0,1⟩ 3)) (.leaf ⟨9,20⟩ ⟨168,16⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,23⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨19,47⟩ ⟨172,0⟩ ⟨0,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_22 : checkTwoVarTree true (540672) (827392) (16384) (8192) (-950272) (294912) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,12⟩ ⟨138,0⟩ ⟨1,0⟩ 4) (.leaf ⟨13,16⟩ ⟨180,-24⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,8⟩ ⟨186,40⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨7,16⟩ ⟨148,-8⟩ ⟨1,0⟩ 5) (.leaf ⟨12,16⟩ ⟨172,-24⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,14⟩ ⟨208,32⟩ ⟨1,0⟩ 4)))
private theorem c_23 : checkTwoVarTree true (540672) (843776) (16384) (8192) (-950272) (294912) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-950272) (294912) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,14⟩ ⟨146,0⟩ ⟨1,0⟩ 5) (.leaf ⟨8,16⟩ ⟨164,8⟩ ⟨1,0⟩ 3)) (.leaf ⟨6,20⟩ ⟨200,40⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨10,14⟩ ⟨152,-14⟩ ⟨1,0⟩ 4) (.leaf ⟨6,12⟩ ⟨146,16⟩ ⟨1,0⟩ 5)) (.leaf ⟨15,22⟩ ⟨218,-4⟩ ⟨1,0⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_25 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-950272) (294912) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-950272) (294912) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-983040) (294912) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,25⟩ ⟨218,42⟩ ⟨1,1⟩ 3)))
private theorem c_28 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-1015808) (360448) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨7,18⟩ ⟨152,6⟩ ⟨1,0⟩ 4) (.leaf ⟨7,18⟩ ⟨158,18⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨8,16⟩ ⟨146,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨7,14⟩ ⟨142,16⟩ ⟨1,0⟩ 4))))
private theorem c_29 : checkTwoVarTree true (540672) (827392) (16384) (8192) (-950272) (360448) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨7,12⟩ ⟨136,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,12⟩ ⟨146,-4⟩ ⟨1,0⟩ 4)) (.leaf ⟨7,16⟩ ⟨188,28⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,13⟩ ⟨152,-2⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_30 : checkTwoVarTree true (540672) (843776) (16384) (8192) (-950272) (360448) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-950272) (360448) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,15⟩ ⟨132,-2⟩ ⟨1,0⟩ 5) (.leaf ⟨7,16⟩ ⟨142,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,16⟩ ⟨150,8⟩ ⟨1,0⟩ 5)) (.leaf ⟨15,21⟩ ⟨218,-20⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨8,14⟩ ⟨156,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (573440) (827392) (16384) (8192) (-950272) (360448) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨3,12⟩ ⟨212,56⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))
private theorem c_33 : checkTwoVarTree true (573440) (843776) (16384) (8192) (-950272) (360448) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-950272) (360448) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-950272) (360448) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := .splitX3 t_28 t_35
private theorem c_36 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-983040) (360448) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_28 c_35
private def t_37 : TwoVarTree := .splitY3 t_27 t_36
private theorem c_37 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-983040) (327680) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_27 c_36
private def t_38 : TwoVarTree := .splitY2 t_20 t_37
private theorem c_38 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-983040) (327680) (65536) (65536) t_38 = true := combine_splitY2 (by decide) c_20 c_37
private def t_39 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨16,57⟩ ⟨218,10⟩ ⟨0,1⟩ 5)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨9,15⟩ ⟨132,-2⟩ ⟨1,0⟩ 4)))))
private theorem c_39 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-1015808) (294912) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨13,17⟩ ⟨128,-16⟩ ⟨1,0⟩ 6) (.leaf ⟨14,16⟩ ⟨138,-18⟩ ⟨1,0⟩ 3)) (.leaf ⟨6,17⟩ ⟨42,-2⟩ ⟨0,0⟩ 5))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨12,17⟩ ⟨156,-8⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨9,15⟩ ⟨138,0⟩ ⟨1,0⟩ 3) (.leaf ⟨9,12⟩ ⟨160,0⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.leaf ⟨7,21⟩ ⟨172,4⟩ ⟨1,0⟩ 6))))
private theorem c_40 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-1015808) (294912) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-1015808) (294912) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨20,65⟩ ⟨218,30⟩ ⟨0,1⟩ 3) (.leaf ⟨17,24⟩ ⟨200,8⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨17,20⟩ ⟨138,-32⟩ ⟨1,0⟩ 4) (.leaf ⟨16,55⟩ ⟨216,28⟩ ⟨0,1⟩ 2)) (.leaf ⟨9,21⟩ ⟨136,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨16,24⟩ ⟨194,8⟩ ⟨1,0⟩ 4)))
private theorem c_42 : checkTwoVarTree true (606208) (794624) (16384) (8192) (-950272) (294912) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨17,62⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨13,21⟩ ⟨218,26⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨8,20⟩ ⟨156,0⟩ ⟨1,0⟩ 4) (.leaf ⟨10,18⟩ ⟨174,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,18⟩ ⟨206,50⟩ ⟨1,0⟩ 3)))
private theorem c_43 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-950272) (294912) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-950272) (294912) (32768) (32768) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨17,21⟩ ⟨186,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨6,20⟩ ⟨214,52⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨17,20⟩ ⟨188,-16⟩ ⟨1,0⟩ 6) (.leaf ⟨15,26⟩ ⟨218,30⟩ ⟨1,0⟩ 2))) (.splitY3 (.leaf ⟨9,20⟩ ⟨192,32⟩ ⟨1,0⟩ 4) (.leaf ⟨8,20⟩ ⟨188,32⟩ ⟨1,0⟩ 5)))
private theorem c_45 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-950272) (294912) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-950272) (294912) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_41 t_46
private theorem c_47 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (294912) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_41 c_46
private def t_48 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨8,13⟩ ⟨154,0⟩ ⟨1,0⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))))
private theorem c_48 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-1015808) (360448) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨8,21⟩ ⟨136,-12⟩ ⟨1,0⟩ 4)) (.leaf ⟨17,43⟩ ⟨206,32⟩ ⟨0,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨8,27⟩ ⟨178,0⟩ ⟨1,0⟩ 4) (.leaf ⟨8,19⟩ ⟨172,16⟩ ⟨1,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (606208) (794624) (16384) (8192) (-950272) (360448) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨14,57⟩ ⟨210,2⟩ ⟨0,1⟩ 3) (.leaf ⟨8,16⟩ ⟨166,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨6,20⟩ ⟨198,48⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨8,16⟩ ⟨166,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨11,16⟩ ⟨188,-12⟩ ⟨1,0⟩ 3)) (.leaf ⟨11,20⟩ ⟨214,16⟩ ⟨1,0⟩ 5)))
private theorem c_50 : checkTwoVarTree true (606208) (811008) (16384) (8192) (-950272) (360448) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-950272) (360448) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨12,15⟩ ⟨148,0⟩ ⟨1,0⟩ 4) (.leaf ⟨8,19⟩ ⟨156,20⟩ ⟨1,0⟩ 3)) (.leaf ⟨8,19⟩ ⟨192,48⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨8,19⟩ ⟨152,8⟩ ⟨1,0⟩ 3) (.leaf ⟨8,19⟩ ⟨172,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨8,23⟩ ⟨200,40⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_52 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-950272) (360448) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-950272) (360448) (32768) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX3 t_48 t_53
private theorem c_54 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (360448) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitY3 t_47 t_54
private theorem c_55 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (327680) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_47 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨2,12⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨8,12⟩ ⟨148,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨8,14⟩ ⟨186,-16⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨8,12⟩ ⟨154,0⟩ ⟨1,0⟩ 5) (.leaf ⟨9,14⟩ ⟨182,0⟩ ⟨1,0⟩ 3)))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_56 : checkTwoVarTree true (606208) (835584) (16384) (16384) (-1015808) (294912) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨5,8⟩ ⟨212,32⟩ ⟨1,0⟩ 3))
private theorem c_57 : checkTwoVarTree true (638976) (835584) (16384) (16384) (-1015808) (294912) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-1015808) (294912) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨4,8⟩ ⟨218,48⟩ ⟨1,0⟩ 7) (.leaf ⟨2,6⟩ ⟨218,90⟩ ⟨1,0⟩ 3)))
private theorem c_59 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-950272) (294912) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (294912) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_61 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-1015808) (360448) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨4,12⟩ ⟨210,68⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨4,12⟩ ⟨218,82⟩ ⟨1,0⟩ 3)))
private theorem c_62 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-950272) (360448) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (360448) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (327680) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitY2 t_55 t_64
private theorem c_65 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-983040) (327680) (65536) (65536) t_65 = true := combine_splitY2 (by decide) c_55 c_64
private def t_66 : TwoVarTree := .splitX2 t_38 t_65
private theorem c_66 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-983040) (327680) (65536) (65536) t_66 = true := combine_splitX2 (by decide) c_38 c_65
private def t_67 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨16,45⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨13,66⟩ ⟨128,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,2⟩ ⟨31,-68⟩ ⟨0,0⟩ 3))
private theorem c_67 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-851968) (294912) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨11,27⟩ ⟨148,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨15,26⟩ ⟨170,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨14,30⟩ ⟨206,20⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨5,15⟩ ⟨28,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨20,71⟩ ⟨152,-2⟩ ⟨0,0⟩ 2))))
private theorem c_68 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-884736) (360448) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨25,62⟩ ⟨126,-20⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨15,24⟩ ⟨196,2⟩ ⟨1,0⟩ 6) (.leaf ⟨10,18⟩ ⟨152,-4⟩ ⟨1,-1⟩ 4))) (.leaf ⟨15,24⟩ ⟨218,20⟩ ⟨1,0⟩ 5))
private theorem c_69 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-884736) (360448) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-884736) (360448) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.leaf ⟨27,67⟩ ⟨128,0⟩ ⟨0,0⟩ 5)
private theorem c_71 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-819200) (360448) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-851968) (360448) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY3 t_67 t_72
private theorem c_73 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-851968) (327680) (65536) (65536) t_73 = true := combine_splitY3 (by decide) c_67 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,51⟩ ⟨112,8⟩ ⟨0,0⟩ 3) (.leaf ⟨8,21⟩ ⟨68,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,25⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨14,24⟩ ⟨218,0⟩ ⟨1,0⟩ 4) (.leaf ⟨5,20⟩ ⟨54,-2⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨16,39⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-7,42⟩ ⟨128,62⟩ ⟨0,0⟩ 3))) (.leaf ⟨8,25⟩ ⟨110,8⟩ ⟨0,0⟩ 5)))
private theorem c_74 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-851968) (327680) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-851968) (327680) (65536) (65536) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨13,41⟩ ⟨112,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨5,20⟩ ⟨72,8⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,12⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨12,29⟩ ⟨218,50⟩ ⟨1,0⟩ 4) (.leaf ⟨14,41⟩ ⟨128,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,41⟩ ⟨136,40⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,24⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_76 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-851968) (327680) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨12,25⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨11,23⟩ ⟨108,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,2⟩ ⟨13,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_77 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-851968) (327680) (65536) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-851968) (327680) (65536) (65536) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-851968) (327680) (65536) (65536) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitX3 t_66 t_79
private theorem c_80 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (327680) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_66 c_79
private def t_81 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨8,15⟩ ⟨144,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))))) .skip)) .skip)
private theorem c_81 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-983040) (458752) (65536) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-1015808) (425984) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨8,12⟩ ⟨142,0⟩ ⟨1,0⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨7,12⟩ ⟨164,0⟩ ⟨1,0⟩ 5) (.leaf ⟨7,12⟩ ⟨176,8⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨176,-2⟩ ⟨1,0⟩ 4)))))
private theorem c_83 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-950272) (425984) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨7,12⟩ ⟨148,16⟩ ⟨1,0⟩ 4) (.leaf ⟨8,16⟩ ⟨184,10⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨3,15⟩ ⟨148,16⟩ ⟨1,0⟩ 4) (.leaf ⟨6,13⟩ ⟨168,16⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨8,14⟩ ⟨208,16⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨8,12⟩ ⟨204,4⟩ ⟨1,0⟩ 5))))
private theorem c_84 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-950272) (425984) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-950272) (425984) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_82 t_85
private theorem c_86 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-983040) (425984) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨5,7⟩ ⟨134,-4⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 7))) .skip))))
private theorem c_87 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-983040) (491520) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-983040) (458752) (65536) (65536) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_81 t_88
private theorem c_89 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-983040) (458752) (65536) (65536) t_89 = true := combine_splitY2 (by decide) c_81 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-1015808) (425984) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨15,41⟩ ⟨168,16⟩ ⟨0,1⟩ 5) (.leaf ⟨8,17⟩ ⟨150,18⟩ ⟨1,0⟩ 4))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨8,13⟩ ⟨144,16⟩ ⟨1,0⟩ 5)))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨11,16⟩ ⟨196,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨7,12⟩ ⟨162,20⟩ ⟨1,0⟩ 5) (.leaf ⟨8,14⟩ ⟨192,24⟩ ⟨1,0⟩ 3)))))
private theorem c_91 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-950272) (425984) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨8,19⟩ ⟨196,24⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_92 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-950272) (425984) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-950272) (425984) (32768) (32768) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX3 t_90 t_93
private theorem c_94 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (425984) (65536) (32768) t_94 = true := combine_splitX3 (by decide) c_90 c_93
private def t_95 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨3,13⟩ ⟨170,48⟩ ⟨1,0⟩ 3))) .skip)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) .skip) (.leaf ⟨7,10⟩ ⟨218,14⟩ ⟨1,0⟩ 4))))
private theorem c_95 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (491520) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-983040) (458752) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨4,11⟩ ⟨208,56⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨4,11⟩ ⟨218,66⟩ ⟨1,0⟩ 3) (.leaf ⟨1,3⟩ ⟨17,0⟩ ⟨0,0⟩ 3))))
private theorem c_97 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (425984) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,14⟩ ⟨180,48⟩ ⟨1,0⟩ 7) (.leaf ⟨5,10⟩ ⟨190,32⟩ ⟨1,0⟩ 4)) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨178,0⟩ ⟨1,-1⟩ 8)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨4,7⟩ ⟨218,34⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨186,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨208,28⟩ ⟨1,-1⟩ 4))))
private theorem c_98 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (491520) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-983040) (458752) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY2 t_96 t_99
private theorem c_100 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-983040) (458752) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitX2 t_89 t_100
private theorem c_101 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-983040) (458752) (65536) (65536) t_101 = true := combine_splitX2 (by decide) c_89 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨9,21⟩ ⟨140,0⟩ ⟨1,0⟩ 3) (.leaf ⟨7,25⟩ ⟨154,2⟩ ⟨1,0⟩ 3))) (.leaf ⟨8,25⟩ ⟨170,30⟩ ⟨1,0⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨7,29⟩ ⟨168,2⟩ ⟨1,0⟩ 3) (.leaf ⟨7,25⟩ ⟨176,16⟩ ⟨1,0⟩ 3))))
private theorem c_102 : checkTwoVarTree true (540672) (794624) (16384) (8192) (-884736) (425984) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨19,48⟩ ⟨218,4⟩ ⟨1,1⟩ 3) (.leaf ⟨20,69⟩ ⟨152,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨4,11⟩ ⟨152,0⟩ ⟨1,0⟩ 5)) (.splitX2 (.leaf ⟨7,20⟩ ⟨184,24⟩ ⟨1,0⟩ 3) (.leaf ⟨11,30⟩ ⟨72,-8⟩ ⟨0,0⟩ 3))))
private theorem c_103 : checkTwoVarTree true (540672) (811008) (16384) (8192) (-884736) (425984) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-884736) (425984) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,23⟩ ⟨164,10⟩ ⟨1,0⟩ 4) (.leaf ⟨7,21⟩ ⟨170,34⟩ ⟨1,0⟩ 4)) (.leaf ⟨15,24⟩ ⟨218,28⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨7,19⟩ ⟨152,8⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,19⟩ ⟨160,22⟩ ⟨1,0⟩ 5)) (.leaf ⟨15,23⟩ ⟨218,0⟩ ⟨1,0⟩ 3)))
private theorem c_105 : checkTwoVarTree true (573440) (794624) (16384) (8192) (-884736) (425984) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨8,19⟩ ⟨186,32⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨194,0⟩ ⟨1,-1⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨7,19⟩ ⟨170,12⟩ ⟨1,0⟩ 3) (.leaf ⟨7,19⟩ ⟨188,24⟩ ⟨1,0⟩ 3)) (.leaf ⟨17,38⟩ ⟨116,-10⟩ ⟨0,0⟩ 4)))
private theorem c_106 : checkTwoVarTree true (573440) (811008) (16384) (8192) (-884736) (425984) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-884736) (425984) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX2 t_104 t_107
private theorem c_108 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-884736) (425984) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_104 c_107
private def t_109 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨18,39⟩ ⟨120,-8⟩ ⟨0,0⟩ 4))
private theorem c_109 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-819200) (425984) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitX3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-851968) (425984) (65536) (32768) t_110 = true := combine_splitX3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨6,19⟩ ⟨134,8⟩ ⟨1,0⟩ 6) (.leaf ⟨3,20⟩ ⟨140,28⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨3,21⟩ ⟨170,16⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨7,19⟩ ⟨172,16⟩ ⟨1,0⟩ 2) (.leaf ⟨5,7⟩ ⟨138,0⟩ ⟨1,-1⟩ 4)))))
private theorem c_111 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-884736) (475136) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨7,21⟩ ⟨172,18⟩ ⟨1,0⟩ 3) (.leaf ⟨7,19⟩ ⟨182,40⟩ ⟨1,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨4,15⟩ ⟨142,20⟩ ⟨1,0⟩ 5) (.leaf ⟨7,13⟩ ⟨162,20⟩ ⟨1,0⟩ 4)) (.leaf ⟨6,19⟩ ⟨206,44⟩ ⟨1,0⟩ 4)))
private theorem c_112 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-884736) (475136) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-884736) (475136) (32768) (16384) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨8,16⟩ ⟨158,-8⟩ ⟨1,0⟩ 3) (.splitY3 (.leaf ⟨5,7⟩ ⟨132,0⟩ ⟨1,-1⟩ 4) .skip)))) (.splitY2 (.leaf ⟨11,40⟩ ⟨218,20⟩ ⟨1,1⟩ 6) (.splitX2 (.splitY2 (.leaf ⟨4,19⟩ ⟨168,24⟩ ⟨1,0⟩ 2) (.leaf ⟨5,13⟩ ⟨164,40⟩ ⟨1,0⟩ 2)) (.leaf ⟨7,18⟩ ⟨206,16⟩ ⟨1,0⟩ 2)))))
private theorem c_114 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-884736) (507904) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-884736) (491520) (32768) (32768) t_115 = true := combine_splitY3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨20,55⟩ ⟨218,6⟩ ⟨1,1⟩ 2) (.leaf ⟨10,16⟩ ⟨172,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨5,20⟩ ⟨190,40⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨10,19⟩ ⟨154,-4⟩ ⟨1,0⟩ 3) (.splitY2 (.leaf ⟨5,26⟩ ⟨180,14⟩ ⟨1,0⟩ 2) (.leaf ⟨9,12⟩ ⟨158,-4⟩ ⟨1,-1⟩ 3))) (.leaf ⟨8,20⟩ ⟨196,16⟩ ⟨1,-1⟩ 5)))
private theorem c_116 : checkTwoVarTree true (540672) (794624) (16384) (8192) (-819200) (491520) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨8,12⟩ ⟨162,-6⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,12⟩ ⟨180,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨4,12⟩ ⟨208,44⟩ ⟨1,-1⟩ 3)))
private theorem c_117 : checkTwoVarTree true (540672) (811008) (16384) (8192) (-819200) (491520) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree true (540672) (802816) (16384) (16384) (-819200) (491520) (32768) (32768) t_118 = true := combine_splitY2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,25⟩ ⟨218,74⟩ ⟨1,0⟩ 3) (.leaf ⟨13,62⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4))
private theorem c_119 : checkTwoVarTree true (573440) (802816) (16384) (16384) (-819200) (491520) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-819200) (491520) (32768) (32768) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX3 t_115 t_120
private theorem c_121 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-851968) (491520) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_115 c_120
private def t_122 : TwoVarTree := .splitY3 t_110 t_121
private theorem c_122 : checkTwoVarTree true (557056) (802816) (32768) (16384) (-851968) (458752) (65536) (65536) t_122 = true := combine_splitY3 (by decide) c_110 c_121
private def t_123 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨11,23⟩ ⟨218,22⟩ ⟨1,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨8,14⟩ ⟨170,0⟩ ⟨1,0⟩ 4) (.leaf ⟨7,16⟩ ⟨182,14⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,20⟩ ⟨218,34⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨7,19⟩ ⟨218,36⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨1,6⟩ ⟨200,20⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨208,16⟩ ⟨1,-1⟩ 3))))
private theorem c_123 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-884736) (425984) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨15,41⟩ ⟨126,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨2,19⟩ ⟨192,42⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨1,-1⟩ 7)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨6,19⟩ ⟨218,50⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5)))
private theorem c_124 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-884736) (425984) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitX2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-884736) (425984) (32768) (32768) t_125 = true := combine_splitX2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := (.splitX2 (.leaf ⟨11,42⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨218,90⟩ ⟨1,-1⟩ 6))
private theorem c_126 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-819200) (425984) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX3 t_125 t_126
private theorem c_127 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-851968) (425984) (65536) (32768) t_127 = true := combine_splitX3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨4,16⟩ ⟨172,4⟩ ⟨1,0⟩ 3) .skip) (.splitY3 (.leaf ⟨8,16⟩ ⟨192,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨3,5⟩ ⟨122,-8⟩ ⟨1,-1⟩ 6)))) (.leaf ⟨11,15⟩ ⟨208,-12⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,8⟩ ⟨126,0⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨4,7⟩ ⟨130,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-2,18⟩ ⟨182,52⟩ ⟨1,0⟩ 3))))
private theorem c_128 : checkTwoVarTree true (540672) (827392) (16384) (8192) (-884736) (491520) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,15⟩ ⟨174,10⟩ ⟨1,0⟩ 3) .skip) (.leaf ⟨4,7⟩ ⟨126,-4⟩ ⟨1,-1⟩ 4)) (.leaf ⟨2,13⟩ ⟨176,48⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨166,16⟩ ⟨1,-1⟩ 6)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨154,12⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,14⟩ ⟨186,60⟩ ⟨1,0⟩ 4)))
private theorem c_129 : checkTwoVarTree true (540672) (843776) (16384) (8192) (-884736) (491520) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (540672) (835584) (16384) (16384) (-884736) (491520) (32768) (32768) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,12⟩ ⟨180,4⟩ ⟨1,0⟩ 3) (.leaf ⟨5,15⟩ ⟨192,32⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,7⟩ ⟨126,0⟩ ⟨1,-1⟩ 8)) (.splitY2 (.leaf ⟨3,13⟩ ⟨166,34⟩ ⟨1,0⟩ 2) (.leaf ⟨3,5⟩ ⟨150,0⟩ ⟨1,-1⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)))
private theorem c_131 : checkTwoVarTree true (573440) (827392) (16384) (8192) (-884736) (491520) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨148,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨188,40⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨2,3⟩ ⟨144,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨2,3⟩ ⟨144,16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,-1⟩ 4)))
private theorem c_132 : checkTwoVarTree true (573440) (843776) (16384) (8192) (-884736) (491520) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitY2 t_131 t_132
private theorem c_133 : checkTwoVarTree true (573440) (835584) (16384) (16384) (-884736) (491520) (32768) (32768) t_133 = true := combine_splitY2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX2 t_130 t_133
private theorem c_134 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-884736) (491520) (32768) (32768) t_134 = true := combine_splitX2 (by decide) c_130 c_133
private def t_135 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨11,20⟩ ⟨218,0⟩ ⟨1,0⟩ 3) (.leaf ⟨6,11⟩ ⟨218,26⟩ ⟨1,-1⟩ 3)) (.leaf ⟨5,21⟩ ⟨218,58⟩ ⟨1,0⟩ 3))
private theorem c_135 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-819200) (491520) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX3 t_134 t_135
private theorem c_136 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-851968) (491520) (65536) (32768) t_136 = true := combine_splitX3 (by decide) c_134 c_135
private def t_137 : TwoVarTree := .splitY3 t_127 t_136
private theorem c_137 : checkTwoVarTree true (557056) (835584) (32768) (16384) (-851968) (458752) (65536) (65536) t_137 = true := combine_splitY3 (by decide) c_127 c_136
private def t_138 : TwoVarTree := .splitY2 t_122 t_137
private theorem c_138 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-851968) (458752) (65536) (65536) t_138 = true := combine_splitY2 (by decide) c_122 c_137
private def t_139 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨15,23⟩ ⟨218,14⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨8,12⟩ ⟨178,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨11,21⟩ ⟨218,26⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨18,39⟩ ⟨142,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨9,19⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,23⟩ ⟨218,54⟩ ⟨1,0⟩ 2)))
private theorem c_139 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-884736) (425984) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitX2 (.leaf ⟨12,23⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.leaf ⟨11,25⟩ ⟨152,0⟩ ⟨0,0⟩ 2))
private theorem c_140 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-819200) (425984) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX3 t_139 t_140
private theorem c_141 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-851968) (425984) (65536) (32768) t_141 = true := combine_splitX3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨4,19⟩ ⟨172,40⟩ ⟨1,0⟩ 3)) (.leaf ⟨13,22⟩ ⟨218,6⟩ ⟨1,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨8,15⟩ ⟨186,12⟩ ⟨1,0⟩ 4)) (.leaf ⟨12,18⟩ ⟨218,-6⟩ ⟨1,0⟩ 4))) (.splitY3 (.leaf ⟨11,17⟩ ⟨218,4⟩ ⟨1,0⟩ 7) (.splitX3 (.leaf ⟨10,13⟩ ⟨204,-12⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))))
private theorem c_142 : checkTwoVarTree true (606208) (802816) (16384) (16384) (-884736) (491520) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,15⟩ ⟨200,40⟩ ⟨1,0⟩ 3) (.leaf ⟨9,10⟩ ⟨178,-14⟩ ⟨1,-1⟩ 3)) (.leaf ⟨7,12⟩ ⟨190,24⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,13⟩ ⟨188,24⟩ ⟨1,0⟩ 3) (.leaf ⟨7,9⟩ ⟨144,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-3,41⟩ ⟨132,36⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,12⟩ ⟨200,8⟩ ⟨1,-1⟩ 4))) (.leaf ⟨7,14⟩ ⟨218,58⟩ ⟨1,0⟩ 4))
private theorem c_143 : checkTwoVarTree true (638976) (802816) (16384) (16384) (-884736) (491520) (32768) (32768) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitX2 t_142 t_143
private theorem c_144 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-884736) (491520) (32768) (32768) t_144 = true := combine_splitX2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨7,23⟩ ⟨218,74⟩ ⟨1,0⟩ 2)) (.leaf ⟨10,23⟩ ⟨120,-4⟩ ⟨0,0⟩ 3))
private theorem c_145 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-819200) (491520) (32768) (32768) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitX3 t_144 t_145
private theorem c_146 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-851968) (491520) (65536) (32768) t_146 = true := combine_splitX3 (by decide) c_144 c_145
private def t_147 : TwoVarTree := .splitY3 t_141 t_146
private theorem c_147 : checkTwoVarTree true (622592) (802816) (32768) (16384) (-851968) (458752) (65536) (65536) t_147 = true := combine_splitY3 (by decide) c_141 c_146
private def t_148 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨9,19⟩ ⟨218,42⟩ ⟨1,0⟩ 3) (.leaf ⟨9,25⟩ ⟨152,8⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_148 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-851968) (425984) (65536) (32768) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨4,15⟩ ⟨218,86⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨208,48⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨2,4⟩ ⟨152,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨192,40⟩ ⟨1,-1⟩ 5))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5))
private theorem c_149 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-884736) (491520) (32768) (32768) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := (.splitX2 (.leaf ⟨1,3⟩ ⟨212,90⟩ ⟨1,-1⟩ 4) (.leaf ⟨3,6⟩ ⟨58,0⟩ ⟨0,0⟩ 2))
private theorem c_150 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-819200) (491520) (32768) (32768) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitX3 t_149 t_150
private theorem c_151 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-851968) (491520) (65536) (32768) t_151 = true := combine_splitX3 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .splitY3 t_148 t_151
private theorem c_152 : checkTwoVarTree true (622592) (835584) (32768) (16384) (-851968) (458752) (65536) (65536) t_152 = true := combine_splitY3 (by decide) c_148 c_151
private def t_153 : TwoVarTree := .splitY2 t_147 t_152
private theorem c_153 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-851968) (458752) (65536) (65536) t_153 = true := combine_splitY2 (by decide) c_147 c_152
private def t_154 : TwoVarTree := .splitX2 t_138 t_153
private theorem c_154 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-851968) (458752) (65536) (65536) t_154 = true := combine_splitX2 (by decide) c_138 c_153
private def t_155 : TwoVarTree := .splitX3 t_101 t_154
private theorem c_155 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (458752) (131072) (65536) t_155 = true := combine_splitX3 (by decide) c_101 c_154
private def t_156 : TwoVarTree := .splitY3 t_80 t_155
private theorem c_156 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (393216) (131072) (131072) t_156 = true := combine_splitY3 (by decide) c_80 c_155

def s3_tree_232 : TwoVarTree := t_156
theorem s3_cert_232 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-917504) (393216) (131072) (131072) s3_tree_232 = true := c_156

end DualSmale
