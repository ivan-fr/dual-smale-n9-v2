import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-6,-89⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨-1,-83⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨116,0⟩ ⟨-1,-99⟩ ⟨0,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (-851968) (294912) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨3,-51⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨6,-51⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨9,-84⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨136,0⟩ ⟨11,-100⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_1 : checkTwoVarTree true (360448) (802816) (32768) (16384) (-851968) (294912) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨4,-83⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨54,1⟩ ⟨2,-44⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨108,6⟩ ⟨3,-97⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨132,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 2))))
private theorem c_2 : checkTwoVarTree true (344064) (835584) (16384) (16384) (-884736) (294912) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨50,2⟩ ⟨4,-41⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨9,68⟩ ⟨64,-4⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨5,106⟩ ⟨132,4⟩ ⟨0,1⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨-13,117⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,111⟩ ⟨128,-2⟩ ⟨0,0⟩ 2))))
private theorem c_3 : checkTwoVarTree true (376832) (835584) (16384) (16384) (-884736) (294912) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-884736) (294912) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨7,-93⟩ ⟨0,0⟩ 3)
private theorem c_5 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-819200) (294912) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (360448) (835584) (32768) (16384) (-851968) (294912) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (360448) (819200) (32768) (32768) (-851968) (294912) (65536) (32768) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitX2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-851968) (294912) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-41⟩ ⟨0,0⟩ 8) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_9 : checkTwoVarTree true (278528) (860160) (16384) (8192) (-884736) (294912) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨43,118⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-7,127⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨46,119⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨112,4⟩ ⟨-5,-128⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitX2 .skip (.leaf ⟨112,-8⟩ ⟨-9,-128⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨46,119⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨108,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 3))))
private theorem c_10 : checkTwoVarTree true (278528) (876544) (16384) (8192) (-884736) (294912) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (278528) (868352) (16384) (16384) (-884736) (294912) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,-8⟩ ⟨-19,-124⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨116,2⟩ ⟨-3,-128⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 4))
private theorem c_12 : checkTwoVarTree true (311296) (868352) (16384) (16384) (-884736) (294912) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-884736) (294912) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-5,-128⟩ ⟨0,0⟩ 5)
private theorem c_14 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-819200) (294912) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-851968) (294912) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨-8,-77⟩ ⟨0,0⟩ 5) (.leaf ⟨-2,8⟩ ⟨184,24⟩ ⟨1,-1⟩ 4))
private theorem c_16 : checkTwoVarTree true (278528) (892928) (16384) (8192) (-884736) (278528) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨42,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,41⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨1,4⟩ ⟨172,-48⟩ ⟨1,-2⟩ 3) (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-2⟩ 3)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,-2⟩ 3))))) (.leaf ⟨0,1⟩ ⟨168,0⟩ ⟨1,-2⟩ 7))
private theorem c_17 : checkTwoVarTree true (278528) (892928) (16384) (8192) (-884736) (311296) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (278528) (892928) (16384) (8192) (-884736) (294912) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-1,6⟩ ⟨128,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨25,58⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨194,48⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,26⟩ ⟨176,-24⟩ ⟨1,0⟩ 3) (.splitY2 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,-2⟩ 3))) (.leaf ⟨-4,8⟩ ⟨182,56⟩ ⟨1,-1⟩ 3)))
private theorem c_19 : checkTwoVarTree true (278528) (909312) (16384) (8192) (-884736) (294912) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-884736) (294912) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 3) (.leaf ⟨1,80⟩ ⟨140,-4⟩ ⟨0,0⟩ 4))
private theorem c_21 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-884736) (294912) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-884736) (294912) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.leaf ⟨-3,72⟩ ⟨128,0⟩ ⟨0,0⟩ 5)
private theorem c_23 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-819200) (294912) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-851968) (294912) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_15 t_24
private theorem c_25 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-851968) (294912) (65536) (32768) t_25 = true := combine_splitY2 (by decide) c_15 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,62⟩ ⟨66,-2⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨-11,120⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨108,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 2))) (.leaf ⟨32,0⟩ ⟨1,-32⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨11,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨14,89⟩ ⟨132,-16⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,104⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_26 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-851968) (294912) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,77⟩ ⟨124,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨3,40⟩ ⟨72,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))) (.leaf ⟨8,45⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_27 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-851968) (294912) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-851968) (294912) (65536) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-851968) (294912) (65536) (32768) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY2 t_8 t_29
private theorem c_30 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (294912) (65536) (32768) t_30 = true := combine_splitY2 (by decide) c_8 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨-1,-100⟩ ⟨0,0⟩ 4))))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨-27,128⟩ ⟨128,32⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨13,-126⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨16,113⟩ ⟨136,-6⟩ ⟨0,0⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,59⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨13,-127⟩ ⟨0,0⟩ 3)))))))
private theorem c_31 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-884736) (360448) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-81⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,116⟩ ⟨144,0⟩ ⟨0,0⟩ 6)))) (.splitY2 (.splitX3 .skip (.leaf ⟨11,117⟩ ⟨132,-20⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,49⟩ ⟨168,0⟩ ⟨1,1⟩ 3))) (.leaf ⟨104,0⟩ ⟨-3,-144⟩ ⟨0,0⟩ 3))))
private theorem c_32 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-884736) (344064) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 4)) .skip))) (.leaf ⟨18,43⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨150,-18⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,2⟩ ⟨138,0⟩ ⟨1,-2⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨166,20⟩ ⟨2,-3⟩ 2)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,-3⟩ 3))) (.leaf ⟨0,4⟩ ⟨184,-16⟩ ⟨1,-3⟩ 4))) (.leaf ⟨0,1⟩ ⟨188,24⟩ ⟨1,-2⟩ 4)))
private theorem c_33 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-884736) (344064) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,87⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,5⟩ ⟨136,-12⟩ ⟨1,-1⟩ 4)) (.leaf ⟨3,90⟩ ⟨152,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨136,0⟩ ⟨1,-1⟩ 5))
private theorem c_34 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-884736) (344064) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-884736) (344064) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-884736) (344064) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨-7,-77⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-7,-128⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 3))))
private theorem c_37 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-884736) (376832) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨186,48⟩ ⟨3,-6⟩ 4))) (.leaf ⟨0,3⟩ ⟨166,30⟩ ⟨2,-3⟩ 6))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,1⟩ ⟨120,6⟩ ⟨1,-3⟩ 5))))) (.splitY2 (.splitX2 (.leaf ⟨15,42⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨16,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨148,30⟩ ⟨1,-1⟩ 4)))
private theorem c_38 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-884736) (376832) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨134,-16⟩ ⟨1,-2⟩ 5))) (.leaf ⟨-13,79⟩ ⟨136,16⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨120,4⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨140,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,2⟩ ⟨162,30⟩ ⟨1,-2⟩ 5)))
private theorem c_39 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-884736) (376832) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-884736) (376832) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-884736) (376832) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY3 t_36 t_41
private theorem c_42 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-884736) (360448) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_36 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨26,-1⟩ ⟨-1,-32⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,24⟩ ⟨144,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨-9,50⟩ ⟨72,4⟩ ⟨0,0⟩ 4)) (.leaf ⟨6,93⟩ ⟨144,-8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,19⟩ ⟨128,-4⟩ ⟨1,-1⟩ 4))) (.leaf ⟨-5,45⟩ ⟨72,0⟩ ⟨0,0⟩ 4))))
private theorem c_43 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-884736) (360448) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-3,101⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,92⟩ ⟨128,2⟩ ⟨0,0⟩ 5)) (.leaf ⟨7,91⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-7,88⟩ ⟨126,14⟩ ⟨0,0⟩ 4)))
private theorem c_44 : checkTwoVarTree true (376832) (860160) (16384) (8192) (-884736) (360448) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨6,89⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨146,16⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,11⟩ ⟨116,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨2,17⟩ ⟨122,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,7⟩ ⟨120,0⟩ ⟨1,-1⟩ 3))) (.leaf ⟨2,31⟩ ⟨56,0⟩ ⟨0,0⟩ 3)))
private theorem c_45 : checkTwoVarTree true (376832) (876544) (16384) (8192) (-884736) (360448) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-884736) (360448) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-884736) (360448) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-13,91⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,19⟩ ⟨132,0⟩ ⟨1,0⟩ 3) (.leaf ⟨-2,16⟩ ⟨32,3⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨-8,65⟩ ⟨140,6⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨0,4⟩ ⟨184,52⟩ ⟨1,-1⟩ 3))))
private theorem c_48 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-884736) (360448) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨2,63⟩ ⟨120,-8⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨-1,44⟩ ⟨196,4⟩ ⟨1,1⟩ 2) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,4⟩ ⟨188,36⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨200,64⟩ ⟨1,0⟩ 3) (.leaf ⟨0,7⟩ ⟨188,46⟩ ⟨1,0⟩ 3)))
private theorem c_49 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-884736) (360448) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-884736) (360448) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-884736) (360448) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX2 t_42 t_51
private theorem c_52 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-884736) (360448) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_42 c_51
private def t_53 : TwoVarTree := .splitY2 t_31 t_52
private theorem c_53 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-884736) (360448) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_31 c_52
private def t_54 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨2,69⟩ ⟨146,-6⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨7,94⟩ ⟨144,-10⟩ ⟨0,0⟩ 5) (.leaf ⟨15,82⟩ ⟨144,-10⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 3))))
private theorem c_54 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-819200) (360448) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (360448) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_30 t_55
private theorem c_56 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-851968) (327680) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_30 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨118,0⟩ ⟨15,-87⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨13,-82⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨13,112⟩ ⟨128,8⟩ ⟨0,1⟩ 2))))
private theorem c_57 : checkTwoVarTree true (409600) (802816) (16384) (16384) (-884736) (294912) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨31,0⟩ ⟨5,-23⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨14,73⟩ ⟨64,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,74⟩ ⟨68,12⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨-15,143⟩ ⟨144,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨120,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 2))))
private theorem c_58 : checkTwoVarTree true (442368) (802816) (16384) (16384) (-884736) (294912) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-884736) (294912) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨17,-92⟩ ⟨0,0⟩ 3)
private theorem c_60 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-819200) (294912) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-851968) (294912) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨110,6⟩ ⟨21,-98⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 .skip (.leaf ⟨11,99⟩ ⟨128,16⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨14,117⟩ ⟨130,8⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨29,121⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_62 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-851968) (360448) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-851968) (327680) (65536) (65536) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨18,101⟩ ⟨130,0⟩ ⟨0,1⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨4,84⟩ ⟨128,16⟩ ⟨0,1⟩ 2)) (.leaf ⟨128,4⟩ ⟨19,-135⟩ ⟨0,0⟩ 2))) (.leaf ⟨-8,125⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨23,126⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨15,104⟩ ⟨144,0⟩ ⟨0,0⟩ 7))) (.leaf ⟨8,101⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_64 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-851968) (294912) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨7,59⟩ ⟨64,2⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,60⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨110,-24⟩ ⟨-32,-129⟩ ⟨0,0⟩ 5) (.leaf ⟨4,16⟩ ⟨136,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨10,25⟩ ⟨180,-8⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,101⟩ ⟨140,4⟩ ⟨0,0⟩ 4))))
private theorem c_65 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-884736) (360448) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,110⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,25⟩ ⟨136,8⟩ ⟨1,0⟩ 5)) (.leaf ⟨112,-2⟩ ⟨24,-143⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨15,65⟩ ⟨218,4⟩ ⟨1,1⟩ 3)))
private theorem c_66 : checkTwoVarTree true (442368) (827392) (16384) (8192) (-884736) (360448) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨7,24⟩ ⟨160,-12⟩ ⟨1,0⟩ 3) (.leaf ⟨6,16⟩ ⟨148,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,77⟩ ⟨124,-4⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨7,56⟩ ⟨212,-8⟩ ⟨1,1⟩ 4) (.leaf ⟨5,16⟩ ⟨142,8⟩ ⟨1,0⟩ 4)) (.leaf ⟨11,80⟩ ⟨132,-2⟩ ⟨0,0⟩ 3)))
private theorem c_67 : checkTwoVarTree true (442368) (843776) (16384) (8192) (-884736) (360448) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-884736) (360448) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitX2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-884736) (360448) (32768) (32768) t_69 = true := combine_splitX2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.splitX2 (.leaf ⟨5,92⟩ ⟨124,4⟩ ⟨0,0⟩ 5) (.leaf ⟨12,81⟩ ⟨128,4⟩ ⟨0,0⟩ 3))
private theorem c_70 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-819200) (360448) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-851968) (360448) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY3 t_64 t_71
private theorem c_72 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-851968) (327680) (65536) (65536) t_72 = true := combine_splitY3 (by decide) c_64 c_71
private def t_73 : TwoVarTree := .splitY2 t_63 t_72
private theorem c_73 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-851968) (327680) (65536) (65536) t_73 = true := combine_splitY2 (by decide) c_63 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨100,-12⟩ ⟨33,-171⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨17,93⟩ ⟨144,4⟩ ⟨0,1⟩ 5) (.leaf ⟨126,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,124⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨28,125⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨15,99⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_74 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-851968) (294912) (65536) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨36,125⟩ ⟨136,-8⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨14,117⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨56,8⟩ ⟨11,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨18,107⟩ ⟨136,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨116,16⟩ ⟨49,-144⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,19⟩ ⟨130,4⟩ ⟨1,0⟩ 4))) (.leaf ⟨1,101⟩ ⟨136,8⟩ ⟨0,0⟩ 4))))
private theorem c_75 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-884736) (360448) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,23⟩ ⟨134,-8⟩ ⟨1,0⟩ 3))) (.leaf ⟨21,80⟩ ⟨218,10⟩ ⟨1,1⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨12,59⟩ ⟨218,10⟩ ⟨1,1⟩ 3) (.leaf ⟨11,20⟩ ⟨154,-4⟩ ⟨1,0⟩ 4)) (.leaf ⟨14,24⟩ ⟨202,8⟩ ⟨1,0⟩ 4))))
private theorem c_76 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-884736) (360448) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-884736) (360448) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.leaf ⟨22,107⟩ ⟨140,4⟩ ⟨0,0⟩ 4) (.leaf ⟨96,6⟩ ⟨51,-142⟩ ⟨0,0⟩ 3))
private theorem c_78 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-819200) (360448) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-851968) (360448) (65536) (32768) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY3 t_74 t_79
private theorem c_80 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-851968) (327680) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-9,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 2)) (.leaf ⟨40,-1⟩ ⟨22,-84⟩ ⟨0,0⟩ 4))
private theorem c_81 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-851968) (294912) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨-5,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨12,25⟩ ⟨210,16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,21⟩ ⟨136,2⟩ ⟨1,0⟩ 5) (.leaf ⟨5,19⟩ ⟨148,2⟩ ⟨1,0⟩ 4)) (.leaf ⟨13,25⟩ ⟨200,-10⟩ ⟨1,0⟩ 3)))
private theorem c_82 : checkTwoVarTree true (475136) (827392) (16384) (8192) (-884736) (360448) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨6,20⟩ ⟨176,20⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨168,0⟩ ⟨1,-1⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨5,18⟩ ⟨158,8⟩ ⟨1,0⟩ 3) (.leaf ⟨6,16⟩ ⟨166,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 5)))
private theorem c_83 : checkTwoVarTree true (475136) (843776) (16384) (8192) (-884736) (360448) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-884736) (360448) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-3,76⟩ ⟨130,8⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨12,89⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨9,64⟩ ⟨130,-4⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨6,20⟩ ⟨204,56⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5)))
private theorem c_85 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-884736) (360448) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-884736) (360448) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 2)
private theorem c_87 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-819200) (360448) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-851968) (360448) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY3 t_81 t_88
private theorem c_89 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-851968) (327680) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_81 c_88
private def t_90 : TwoVarTree := .splitY2 t_80 t_89
private theorem c_90 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-851968) (327680) (65536) (65536) t_90 = true := combine_splitY2 (by decide) c_80 c_89
private def t_91 : TwoVarTree := .splitX2 t_73 t_90
private theorem c_91 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-851968) (327680) (65536) (65536) t_91 = true := combine_splitX2 (by decide) c_73 c_90
private def t_92 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨13,76⟩ ⟨140,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨-10,-63⟩ ⟨0,0⟩ 4)) (.leaf ⟨80,0⟩ ⟨30,-179⟩ ⟨0,0⟩ 4))
private theorem c_92 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-851968) (294912) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,18⟩ ⟨152,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨4,16⟩ ⟨152,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨2,15⟩ ⟨128,12⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨-17,82⟩ ⟨126,10⟩ ⟨0,0⟩ 5) (.leaf ⟨-13,51⟩ ⟨88,10⟩ ⟨0,0⟩ 4))) (.leaf ⟨-12,47⟩ ⟨80,24⟩ ⟨0,0⟩ 3)))
private theorem c_93 : checkTwoVarTree true (409600) (860160) (16384) (8192) (-884736) (360448) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨10,61⟩ ⟨110,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨188,16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-5,39⟩ ⟨218,48⟩ ⟨1,1⟩ 3) (.leaf ⟨-8,61⟩ ⟨120,4⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,-1⟩ 4)))
private theorem c_94 : checkTwoVarTree true (409600) (876544) (16384) (8192) (-884736) (360448) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-884736) (360448) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,56⟩ ⟨218,16⟩ ⟨1,1⟩ 2) (.leaf ⟨0,0⟩ ⟨142,16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨5,56⟩ ⟨218,2⟩ ⟨1,1⟩ 3)) (.splitY3 (.leaf ⟨-5,66⟩ ⟨144,10⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨3,64⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨188,40⟩ ⟨1,-1⟩ 3))))
private theorem c_96 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-884736) (360448) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-884736) (360448) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 3)
private theorem c_98 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-819200) (360448) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-851968) (360448) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_92 t_99
private theorem c_100 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-851968) (327680) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_92 c_99
private def t_101 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,21⟩ ⟨50,-6⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨5,27⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_101 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-851968) (294912) (65536) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,6⟩ ⟨214,54⟩ ⟨1,0⟩ 4) (.leaf ⟨3,13⟩ ⟨202,26⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 7)) (.splitX2 (.leaf ⟨1,5⟩ ⟨174,-18⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 7)))
private theorem c_102 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-851968) (360448) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-851968) (327680) (65536) (65536) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY2 t_100 t_103
private theorem c_104 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-851968) (327680) (65536) (65536) t_104 = true := combine_splitY2 (by decide) c_100 c_103
private def t_105 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,34⟩ ⟨80,0⟩ ⟨0,0⟩ 6) (.leaf ⟨13,42⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨10,25⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_105 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-851968) (294912) (65536) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,40⟩ ⟨88,-2⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨14,63⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨190,16⟩ ⟨1,-1⟩ 3))) (.leaf ⟨5,16⟩ ⟨218,38⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨3,13⟩ ⟨204,76⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨216,90⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,25⟩ ⟨120,-4⟩ ⟨0,0⟩ 2)))
private theorem c_106 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-851968) (360448) (65536) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-851968) (327680) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,13⟩ ⟨54,6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨218,66⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨1,7⟩ ⟨218,90⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2)) (.leaf ⟨5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_108 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-851968) (327680) (65536) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-851968) (327680) (65536) (65536) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX2 t_104 t_109
private theorem c_110 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-851968) (327680) (65536) (65536) t_110 = true := combine_splitX2 (by decide) c_104 c_109
private def t_111 : TwoVarTree := .splitY2 t_91 t_110
private theorem c_111 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-851968) (327680) (65536) (65536) t_111 = true := combine_splitY2 (by decide) c_91 c_110
private def t_112 : TwoVarTree := .splitX2 t_56 t_111
private theorem c_112 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-851968) (327680) (65536) (65536) t_112 = true := combine_splitX2 (by decide) c_56 c_111

def s3_tree_211 : TwoVarTree := t_112
theorem s3_cert_211 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-851968) (327680) (65536) (65536) s3_tree_211 = true := c_112

end DualSmale
