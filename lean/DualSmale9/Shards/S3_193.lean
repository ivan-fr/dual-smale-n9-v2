import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,71⟩ ⟨170,-8⟩ ⟨0,1⟩ 5) (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨128,-16⟩ ⟨1,0⟩ 3))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,12⟩ ⟨136,-16⟩ ⟨1,0⟩ 3))))))))))
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-1015808) (163840) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨52,0⟩ ⟨3,-41⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨48,0⟩ ⟨3,-40⟩ ⟨0,0⟩ 3)))))))
private theorem c_1 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-950272) (163840) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨140,-24⟩ ⟨0,0⟩ ⟨0,1⟩ 1)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,-8⟩ ⟨-11,-122⟩ ⟨0,0⟩ 3) .skip)))))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨108,2⟩ ⟨-4,-83⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨128,4⟩ ⟨-6,-123⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,100⟩ ⟨144,0⟩ ⟨0,1⟩ 3)))))
private theorem c_2 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-950272) (163840) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨20,61⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,0⟩ 5))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨126,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨-2,12⟩ ⟨158,24⟩ ⟨1,0⟩ 4)))
private theorem c_3 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-950272) (147456) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨5,15⟩ ⟨16,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,1⟩ ⟨146,18⟩ ⟨1,0⟩ 6)))
private theorem c_4 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-950272) (180224) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-950272) (163840) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨14,0⟩ ⟨-1,-16⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨104,-10⟩ ⟨-7,-128⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,5⟩ ⟨128,-8⟩ ⟨1,0⟩ 6) (.leaf ⟨1,7⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,7⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,4⟩ ⟨176,16⟩ ⟨1,0⟩ 4))))
private theorem c_6 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-950272) (163840) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-950272) (163840) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (163840) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨6,92⟩ ⟨144,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨1,98⟩ ⟨144,0⟩ ⟨0,1⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨62,1⟩ ⟨0,-64⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨15,0⟩ ⟨0,-16⟩ ⟨0,0⟩ 3))))
private theorem c_9 : checkTwoVarTree true (344064) (868352) (16384) (16384) (-950272) (163840) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨32,-1⟩ ⟨2,-32⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨65,0⟩ ⟨4,-68⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,118⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨68,-4⟩ ⟨-3,-80⟩ ⟨0,0⟩ 4)) (.leaf ⟨68,0⟩ ⟨3,-80⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨11,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨104,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 3))))
private theorem c_10 : checkTwoVarTree true (376832) (868352) (16384) (16384) (-950272) (163840) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-950272) (163840) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨56,-4⟩ ⟨-9,-64⟩ ⟨0,0⟩ 4) (.leaf ⟨72,8⟩ ⟨1,-88⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,27⟩ ⟨34,-1⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_12 : checkTwoVarTree true (344064) (892928) (16384) (8192) (-950272) (163840) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨-1,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨128,16⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,0⟩ 3)))
private theorem c_13 : checkTwoVarTree true (344064) (909312) (16384) (8192) (-950272) (163840) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-950272) (163840) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,59⟩ ⟨174,24⟩ ⟨0,1⟩ 4) (.leaf ⟨0,8⟩ ⟨186,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨-1,64⟩ ⟨86,0⟩ ⟨0,0⟩ 4) (.leaf ⟨14,87⟩ ⟨126,-20⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,0⟩ 5))) (.leaf ⟨-1,93⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_15 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-950272) (163840) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-950272) (163840) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (163840) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitX2 t_8 t_17
private theorem c_18 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-950272) (163840) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_8 c_17
private def t_19 : TwoVarTree := .splitY2 t_1 t_18
private theorem c_19 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-950272) (163840) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_1 c_18
private def t_20 : TwoVarTree := .splitX3 t_0 t_19
private theorem c_20 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (163840) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_0 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-1015808) (229376) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨3,91⟩ ⟨144,8⟩ ⟨0,1⟩ 3)))))) .skip))
private theorem c_22 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-950272) (229376) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 5))))
private theorem c_23 : checkTwoVarTree true (294912) (868352) (32768) (16384) (-950272) (212992) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨39,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2))))) (.splitX2 (.leaf ⟨26,85⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨142,22⟩ ⟨1,0⟩ 3))))
private theorem c_24 : checkTwoVarTree true (278528) (901120) (16384) (16384) (-950272) (212992) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨112,-8⟩ ⟨-7,-144⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨-2,17⟩ ⟨128,16⟩ ⟨1,0⟩ 8)) (.leaf ⟨0,1⟩ ⟨158,24⟩ ⟨1,0⟩ 5)))
private theorem c_25 : checkTwoVarTree true (311296) (901120) (16384) (16384) (-950272) (212992) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (294912) (901120) (32768) (16384) (-950272) (212992) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (212992) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨100,-16⟩ ⟨1,-1⟩ 7))) (.splitX2 (.leaf ⟨0,5⟩ ⟨120,-16⟩ ⟨1,-1⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨88,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨-2,9⟩ ⟨98,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,6⟩ ⟨136,-20⟩ ⟨1,-1⟩ 3)))) (.splitY2 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 3) (.leaf ⟨0,29⟩ ⟨46,0⟩ ⟨0,0⟩ 4)))))
private theorem c_28 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (245760) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (229376) (32768) (32768) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨4,97⟩ ⟨144,6⟩ ⟨0,1⟩ 3))) (.splitX3 .skip (.leaf ⟨112,12⟩ ⟨3,-128⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨3,59⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.leaf ⟨56,0⟩ ⟨4,-71⟩ ⟨0,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-950272) (212992) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨128,-8⟩ ⟨1,0⟩ 4))) (.leaf ⟨-15,89⟩ ⟨128,4⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨124,18⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨162,32⟩ ⟨1,0⟩ 3)))
private theorem c_31 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-950272) (212992) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨9,43⟩ ⟨60,-20⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨144,10⟩ ⟨1,0⟩ 4) (.leaf ⟨0,4⟩ ⟨148,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-950272) (212992) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-950272) (212992) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (212992) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,6⟩ ⟨124,4⟩ ⟨1,0⟩ 5) (.leaf ⟨0,5⟩ ⟨128,12⟩ ⟨1,0⟩ 5))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨1,6⟩ ⟨144,6⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨152,8⟩ ⟨1,0⟩ 4)))))
private theorem c_35 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-966656) (245760) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨44,0⟩ ⟨3,-48⟩ ⟨0,0⟩ 5) (.leaf ⟨112,34⟩ ⟨40,-131⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨9,-128⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨-15,87⟩ ⟨128,6⟩ ⟨0,0⟩ 6) (.leaf ⟨-2,14⟩ ⟨176,32⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨172,48⟩ ⟨1,0⟩ 3))))
private theorem c_36 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-933888) (245760) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (245760) (32768) (16384) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (229376) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitX2 t_29 t_38
private theorem c_39 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-950272) (229376) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_29 c_38
private def t_40 : TwoVarTree := .splitY2 t_22 t_39
private theorem c_40 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-950272) (229376) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_22 c_39
private def t_41 : TwoVarTree := .splitX3 t_21 t_40
private theorem c_41 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (229376) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_21 c_40
private def t_42 : TwoVarTree := .splitY3 t_20 t_41
private theorem c_42 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (196608) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_20 c_41
private def t_43 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,62⟩ ⟨194,36⟩ ⟨0,1⟩ 3)) (.leaf ⟨9,65⟩ ⟨204,18⟩ ⟨0,1⟩ 3)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨5,68⟩ ⟨214,28⟩ ⟨0,1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨5,68⟩ ⟨212,22⟩ ⟨0,1⟩ 5)))))))))
private theorem c_43 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-1015808) (163840) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨6,57⟩ ⟨180,8⟩ ⟨0,1⟩ 3))))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨6,12⟩ ⟨150,-32⟩ ⟨1,0⟩ 3)) .skip)))))))
private theorem c_44 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-1015808) (163840) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨-11,84⟩ ⟨132,0⟩ ⟨0,0⟩ 8) (.splitX3 .skip (.leaf ⟨2,4⟩ ⟨124,0⟩ ⟨1,0⟩ 3)))))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨2,4⟩ ⟨126,-2⟩ ⟨1,0⟩ 3)) .skip)))))
private theorem c_45 : checkTwoVarTree true (409600) (892928) (16384) (8192) (-1015808) (163840) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,14⟩ ⟨118,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,12⟩ ⟨130,-2⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,52⟩ ⟨188,10⟩ ⟨0,1⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨2,4⟩ ⟨116,-10⟩ ⟨1,0⟩ 3) .skip) (.leaf ⟨2,8⟩ ⟨124,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨3,42⟩ ⟨168,20⟩ ⟨0,1⟩ 3))))
private theorem c_46 : checkTwoVarTree true (409600) (909312) (16384) (8192) (-1015808) (163840) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-1015808) (163840) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-11,42⟩ ⟨64,8⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨1,7⟩ ⟨124,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨2,14⟩ ⟨128,-2⟩ ⟨1,0⟩ 6)) (.leaf ⟨2,89⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨132,-12⟩ ⟨1,0⟩ 5)) (.leaf ⟨-1,57⟩ ⟨190,6⟩ ⟨0,1⟩ 3))))
private theorem c_48 : checkTwoVarTree true (442368) (892928) (16384) (8192) (-1015808) (163840) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨-2,43⟩ ⟨194,24⟩ ⟨0,1⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨1,0⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,0⟩ 4))))
private theorem c_49 : checkTwoVarTree true (442368) (909312) (16384) (8192) (-1015808) (163840) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-1015808) (163840) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-1015808) (163840) (32768) (32768) t_51 = true := combine_splitX2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitY2 t_44 t_51
private theorem c_52 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (163840) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_44 c_51
private def t_53 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,47⟩ ⟨218,44⟩ ⟨0,1⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,43⟩ ⟨212,36⟩ ⟨0,1⟩ 3)))))
private theorem c_53 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1032192) (147456) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨96,-14⟩ ⟨-15,-142⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨8,13⟩ ⟨128,-24⟩ ⟨1,0⟩ 6)))) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨11,21⟩ ⟨152,-42⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨3,22⟩ ⟨126,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨12,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,19⟩ ⟨152,-56⟩ ⟨1,0⟩ 4)))
private theorem c_54 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-999424) (147456) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-7,91⟩ ⟨134,2⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨5,19⟩ ⟨134,-10⟩ ⟨1,0⟩ 3))) (.leaf ⟨14,15⟩ ⟨144,-60⟩ ⟨1,0⟩ 3)) (.leaf ⟨5,89⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨11,62⟩ ⟨120,-12⟩ ⟨0,0⟩ 7) (.leaf ⟨1,64⟩ ⟨132,4⟩ ⟨0,0⟩ 3)))
private theorem c_55 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-999424) (147456) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-999424) (147456) (16384) (16384) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_53 t_56
private theorem c_57 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (147456) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .skip
private theorem c_58 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1032192) (180224) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨8,13⟩ ⟨128,-22⟩ ⟨1,0⟩ 6))) .skip) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨3,18⟩ ⟨122,0⟩ ⟨1,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨10,11⟩ ⟨138,-46⟩ ⟨1,0⟩ 3) (.leaf ⟨2,23⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨11,46⟩ ⟨188,20⟩ ⟨0,1⟩ 3)))
private theorem c_59 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-999424) (180224) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,57⟩ ⟨200,32⟩ ⟨0,1⟩ 3) (.leaf ⟨-5,86⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨3,43⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨18,43⟩ ⟨208,16⟩ ⟨0,1⟩ 2))) (.splitX2 (.leaf ⟨11,45⟩ ⟨208,32⟩ ⟨0,1⟩ 3) (.leaf ⟨1,63⟩ ⟨134,0⟩ ⟨0,0⟩ 6)))
private theorem c_60 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-999424) (180224) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-999424) (180224) (16384) (16384) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX3 t_58 t_61
private theorem c_62 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (180224) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_58 c_61
private def t_63 : TwoVarTree := .splitY3 t_57 t_62
private theorem c_63 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (163840) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_57 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨3,45⟩ ⟨200,22⟩ ⟨0,1⟩ 3)) (.leaf ⟨1,42⟩ ⟨218,72⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨3,10⟩ ⟨128,-2⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 4))))
private theorem c_64 : checkTwoVarTree true (475136) (892928) (16384) (8192) (-1015808) (163840) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,36⟩ ⟨194,40⟩ ⟨0,1⟩ 2) (.leaf ⟨2,12⟩ ⟨144,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,4⟩ ⟨128,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,0⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨4,7⟩ ⟨184,-8⟩ ⟨1,0⟩ 5)))
private theorem c_65 : checkTwoVarTree true (475136) (909312) (16384) (8192) (-1015808) (163840) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-1015808) (163840) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨1,0⟩ 6) (.leaf ⟨3,9⟩ ⟨110,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨3,4⟩ ⟨130,-20⟩ ⟨1,0⟩ 3)) (.leaf ⟨-3,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 7)) (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨130,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_67 : checkTwoVarTree true (507904) (892928) (16384) (8192) (-1015808) (163840) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨160,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))
private theorem c_68 : checkTwoVarTree true (507904) (909312) (16384) (8192) (-1015808) (163840) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-1015808) (163840) (32768) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_66 t_69
private theorem c_70 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-1015808) (163840) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitY2 t_63 t_70
private theorem c_71 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-1015808) (163840) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_63 c_70
private def t_72 : TwoVarTree := .splitX2 t_52 t_71
private theorem c_72 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-1015808) (163840) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_52 c_71
private def t_73 : TwoVarTree := .splitY2 t_43 t_72
private theorem c_73 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-1015808) (163840) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_43 c_72
private def t_74 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨16,-81⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨102,6⟩ ⟨16,-79⟩ ⟨0,0⟩ 3)))))
private theorem c_74 : checkTwoVarTree true (425984) (802816) (32768) (16384) (-950272) (163840) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨108,0⟩ ⟨11,-82⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨100,2⟩ ⟨11,-80⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨-10,139⟩ ⟨128,16⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨-18,137⟩ ⟨128,32⟩ ⟨0,0⟩ 3))))
private theorem c_75 : checkTwoVarTree true (409600) (835584) (16384) (16384) (-950272) (163840) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨13,68⟩ ⟨64,-2⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨126,0⟩ ⟨22,-119⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨5,65⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨118,16⟩ ⟨26,-125⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,119⟩ ⟨128,8⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨22,119⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨29,111⟩ ⟨128,-16⟩ ⟨0,0⟩ 3))))
private theorem c_76 : checkTwoVarTree true (442368) (835584) (16384) (16384) (-950272) (163840) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (425984) (835584) (32768) (16384) (-950272) (163840) (32768) (32768) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitY2 t_74 t_77
private theorem c_78 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-950272) (163840) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨25,-91⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨108,4⟩ ⟨25,-79⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨112,-4⟩ ⟨19,-95⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨23,102⟩ ⟨198,12⟩ ⟨0,1⟩ 3))))
private theorem c_79 : checkTwoVarTree true (475136) (802816) (16384) (16384) (-950272) (163840) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨55,109⟩ ⟨212,-4⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨51,105⟩ ⟨200,-10⟩ ⟨0,1⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨29,89⟩ ⟨184,-4⟩ ⟨0,1⟩ 3) (.leaf ⟨120,-10⟩ ⟨1,-128⟩ ⟨0,0⟩ 3)) (.leaf ⟨15,126⟩ ⟨132,20⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨9,57⟩ ⟨64,-6⟩ ⟨0,0⟩ 4)) (.leaf ⟨116,12⟩ ⟨41,-122⟩ ⟨0,0⟩ 2))))
private theorem c_80 : checkTwoVarTree true (507904) (802816) (16384) (16384) (-950272) (163840) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-950272) (163840) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,-22⟩ ⟨-17,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨104,-28⟩ ⟨-21,-111⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,116⟩ ⟨128,4⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨116,-14⟩ ⟨-14,-127⟩ ⟨0,0⟩ 4)) (.leaf ⟨17,112⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_82 : checkTwoVarTree true (475136) (827392) (16384) (8192) (-950272) (163840) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-16,-127⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-12,97⟩ ⟨120,20⟩ ⟨0,0⟩ 5) (.leaf ⟨9,80⟩ ⟨208,12⟩ ⟨0,1⟩ 2)) (.leaf ⟨4,49⟩ ⟨66,7⟩ ⟨0,0⟩ 2)))
private theorem c_83 : checkTwoVarTree true (475136) (843776) (16384) (8192) (-950272) (163840) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-950272) (163840) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-5,109⟩ ⟨128,16⟩ ⟨0,0⟩ 7) (.leaf ⟨17,127⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨1,91⟩ ⟨128,4⟩ ⟨0,0⟩ 4) (.leaf ⟨7,89⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))
private theorem c_85 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-950272) (163840) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-950272) (163840) (32768) (32768) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_81 t_86
private theorem c_87 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (163840) (32768) (32768) t_87 = true := combine_splitY2 (by decide) c_81 c_86
private def t_88 : TwoVarTree := .splitX2 t_78 t_87
private theorem c_88 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-950272) (163840) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_78 c_87
private def t_89 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,6⟩ ⟨14,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨5,119⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨112,6⟩ ⟨14,-127⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨13,115⟩ ⟨128,-16⟩ ⟨0,0⟩ 5)) (.leaf ⟨112,4⟩ ⟨23,-127⟩ ⟨0,0⟩ 3)))
private theorem c_89 : checkTwoVarTree true (409600) (860160) (16384) (8192) (-950272) (163840) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨15,-127⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨108,16⟩ ⟨13,-143⟩ ⟨0,0⟩ 5) (.leaf ⟨-9,100⟩ ⟨136,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_90 : checkTwoVarTree true (409600) (876544) (16384) (8192) (-950272) (163840) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-950272) (163840) (32768) (32768) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,64⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,106⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨108,-20⟩ ⟨-26,-141⟩ ⟨0,0⟩ 3)) (.leaf ⟨23,93⟩ ⟨128,-16⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨-1,89⟩ ⟨126,2⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨7,41⟩ ⟨60,-14⟩ ⟨0,0⟩ 6) (.leaf ⟨0,4⟩ ⟨172,32⟩ ⟨1,0⟩ 4))))
private theorem c_92 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-950272) (163840) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-950272) (163840) (32768) (32768) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨8,47⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,69⟩ ⟨184,0⟩ ⟨0,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨1,32⟩ ⟨57,-3⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_94 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-950272) (163840) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (163840) (32768) (32768) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,91⟩ ⟨128,6⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨17,82⟩ ⟨120,-26⟩ ⟨0,0⟩ 6) (.leaf ⟨4,14⟩ ⟨176,16⟩ ⟨1,0⟩ 3))) (.leaf ⟨12,63⟩ ⟨112,-10⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨1,40⟩ ⟨72,4⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_96 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-950272) (163840) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨206,52⟩ ⟨1,0⟩ 4)) (.leaf ⟨11,44⟩ ⟨136,0⟩ ⟨0,0⟩ 4))
private theorem c_97 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-950272) (163840) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitY2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-950272) (163840) (32768) (32768) t_98 = true := combine_splitY2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitX2 t_95 t_98
private theorem c_99 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-950272) (163840) (32768) (32768) t_99 = true := combine_splitX2 (by decide) c_95 c_98
private def t_100 : TwoVarTree := .splitY2 t_88 t_99
private theorem c_100 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-950272) (163840) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_88 c_99
private def t_101 : TwoVarTree := .splitX3 t_73 t_100
private theorem c_101 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (163840) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_73 c_100
private def t_102 : TwoVarTree := .skip
private theorem c_102 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-1015808) (229376) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨136,-18⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨1,12⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨1,0⟩ 3))))) (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨2,6⟩ ⟨124,0⟩ ⟨1,0⟩ 5) .skip)) (.splitY2 (.leaf ⟨3,10⟩ ⟨118,-6⟩ ⟨1,0⟩ 5) (.leaf ⟨5,11⟩ ⟨140,-8⟩ ⟨1,0⟩ 3)))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,6⟩ ⟨136,2⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨1,0⟩ 4))))))
private theorem c_103 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (212992) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨126,0⟩ ⟨1,0⟩ 4))) (.splitX2 (.leaf ⟨-11,34⟩ ⟨162,58⟩ ⟨0,1⟩ 3) (.leaf ⟨1,2⟩ ⟨144,4⟩ ⟨1,0⟩ 5))))))
private theorem c_104 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (245760) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (229376) (32768) (32768) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨4,22⟩ ⟨134,-8⟩ ⟨1,0⟩ 4) .skip)) (.leaf ⟨6,41⟩ ⟨176,32⟩ ⟨0,1⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,49⟩ ⟨176,8⟩ ⟨0,1⟩ 3))))))
private theorem c_106 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-1015808) (229376) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨7,9⟩ ⟨130,-26⟩ ⟨1,0⟩ 5) (.splitX3 .skip (.leaf ⟨5,8⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨5,8⟩ ⟨114,-16⟩ ⟨1,0⟩ 5) (.splitX3 .skip (.leaf ⟨4,51⟩ ⟨214,50⟩ ⟨0,1⟩ 2))) (.leaf ⟨6,12⟩ ⟨130,-12⟩ ⟨1,0⟩ 4)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,12⟩ ⟨118,-2⟩ ⟨1,0⟩ 8)))))
private theorem c_107 : checkTwoVarTree true (507904) (860160) (16384) (8192) (-1015808) (229376) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨-2,53⟩ ⟨218,34⟩ ⟨0,1⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨-4,51⟩ ⟨192,20⟩ ⟨0,1⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨1,0⟩ 3)))))
private theorem c_108 : checkTwoVarTree true (507904) (876544) (16384) (8192) (-1015808) (229376) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-1015808) (229376) (32768) (32768) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX2 t_106 t_109
private theorem c_110 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (229376) (32768) (32768) t_110 = true := combine_splitX2 (by decide) c_106 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨7,10⟩ ⟨154,-32⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,0⟩ 4))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨4,10⟩ ⟨132,-12⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨130,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,0⟩ 5)))) (.splitY3 (.splitX3 (.leaf ⟨3,34⟩ ⟨192,34⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))))
private theorem c_111 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-1015808) (229376) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_112 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-1015808) (229376) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-1015808) (229376) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitY2 t_110 t_113
private theorem c_114 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-1015808) (229376) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_110 c_113
private def t_115 : TwoVarTree := .splitX2 t_105 t_114
private theorem c_115 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-1015808) (229376) (32768) (32768) t_115 = true := combine_splitX2 (by decide) c_105 c_114
private def t_116 : TwoVarTree := .splitY2 t_102 t_115
private theorem c_116 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-1015808) (229376) (32768) (32768) t_116 = true := combine_splitY2 (by decide) c_102 c_115
private def t_117 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨16,-77⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY2 .skip (.leaf ⟨128,8⟩ ⟨17,-127⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨27,88⟩ ⟨154,-8⟩ ⟨0,1⟩ 4) (.leaf ⟨15,109⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨66,2⟩ ⟨4,-71⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨5,58⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨16,127⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))))
private theorem c_117 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-950272) (229376) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨30,101⟩ ⟨160,-8⟩ ⟨0,1⟩ 7)) (.splitX3 .skip (.leaf ⟨24,93⟩ ⟨178,4⟩ ⟨0,1⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨27,103⟩ ⟨198,10⟩ ⟨0,1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨32,0⟩ ⟨-1,-32⟩ ⟨0,0⟩ 4)) (.leaf ⟨8,55⟩ ⟨64,2⟩ ⟨0,0⟩ 3))))
private theorem c_118 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-950272) (212992) (32768) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨3,78⟩ ⟨160,34⟩ ⟨0,1⟩ 3) (.leaf ⟨120,-22⟩ ⟨-9,-128⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨128,0⟩ ⟨1,-128⟩ ⟨0,0⟩ 5) (.leaf ⟨60,0⟩ ⟨7,-72⟩ ⟨0,0⟩ 4))))
private theorem c_119 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-950272) (245760) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-950272) (229376) (32768) (32768) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,12⟩ ⟨31,-128⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-9,128⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,65⟩ ⟨176,24⟩ ⟨0,1⟩ 2)) (.leaf ⟨9,66⟩ ⟨184,16⟩ ⟨0,1⟩ 3)) (.leaf ⟨10,91⟩ ⟨128,2⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨8,64⟩ ⟨168,6⟩ ⟨0,1⟩ 3)) (.leaf ⟨-4,45⟩ ⟨64,10⟩ ⟨0,0⟩ 3))))
private theorem c_121 : checkTwoVarTree true (475136) (835584) (16384) (16384) (-950272) (229376) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨10,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨48,-2⟩ ⟨-3,-64⟩ ⟨0,0⟩ 4)) (.leaf ⟨16,91⟩ ⟨128,-4⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨5,75⟩ ⟨188,8⟩ ⟨0,1⟩ 2) .skip)) (.splitY2 (.leaf ⟨9,62⟩ ⟨180,26⟩ ⟨0,1⟩ 3) (.leaf ⟨-3,66⟩ ⟨200,44⟩ ⟨0,1⟩ 2))) (.leaf ⟨4,89⟩ ⟨128,8⟩ ⟨0,0⟩ 3)))
private theorem c_122 : checkTwoVarTree true (507904) (827392) (16384) (8192) (-950272) (229376) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨-5,43⟩ ⟨64,4⟩ ⟨0,0⟩ 4) (.leaf ⟨7,16⟩ ⟨132,-2⟩ ⟨1,0⟩ 5)) (.leaf ⟨6,13⟩ ⟨180,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨3,66⟩ ⟨188,20⟩ ⟨0,1⟩ 2) (.leaf ⟨8,18⟩ ⟨144,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨5,44⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_123 : checkTwoVarTree true (507904) (843776) (16384) (8192) (-950272) (229376) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (507904) (835584) (16384) (16384) (-950272) (229376) (32768) (32768) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitX2 t_121 t_124
private theorem c_125 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-950272) (229376) (32768) (32768) t_125 = true := combine_splitX2 (by decide) c_121 c_124
private def t_126 : TwoVarTree := .splitY2 t_120 t_125
private theorem c_126 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (229376) (32768) (32768) t_126 = true := combine_splitY2 (by decide) c_120 c_125
private def t_127 : TwoVarTree := .splitX2 t_117 t_126
private theorem c_127 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-950272) (229376) (32768) (32768) t_127 = true := combine_splitX2 (by decide) c_117 c_126
private def t_128 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,6⟩ ⟨16,-135⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-16,127⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,6⟩ ⟨112,4⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,66⟩ ⟨160,4⟩ ⟨0,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨-9,54⟩ ⟨150,26⟩ ⟨0,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))))
private theorem c_128 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-950272) (229376) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-21,109⟩ ⟨144,16⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨9,64⟩ ⟨164,4⟩ ⟨0,1⟩ 2) (.leaf ⟨7,68⟩ ⟨174,0⟩ ⟨0,1⟩ 2))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,16⟩ ⟨120,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨-1,45⟩ ⟨64,4⟩ ⟨0,0⟩ 3)))
private theorem c_129 : checkTwoVarTree true (442368) (860160) (16384) (8192) (-950272) (229376) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,43⟩ ⟨64,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,0⟩ 7)) (.leaf ⟨2,8⟩ ⟨176,32⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-7,58⟩ ⟨160,24⟩ ⟨0,1⟩ 2) (.leaf ⟨1,4⟩ ⟨136,2⟩ ⟨1,0⟩ 4)) (.leaf ⟨3,44⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,11⟩ ⟨176,32⟩ ⟨1,0⟩ 4)))
private theorem c_130 : checkTwoVarTree true (442368) (876544) (16384) (8192) (-950272) (229376) (32768) (32768) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY2 t_129 t_130
private theorem c_131 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-950272) (229376) (32768) (32768) t_131 = true := combine_splitY2 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .splitX2 t_128 t_131
private theorem c_132 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-950272) (229376) (32768) (32768) t_132 = true := combine_splitX2 (by decide) c_128 c_131
private def t_133 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,60⟩ ⟨168,12⟩ ⟨0,1⟩ 5) (.leaf ⟨0,0⟩ ⟨174,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.leaf ⟨1,4⟩ ⟨128,16⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨0,2⟩ ⟨156,16⟩ ⟨1,0⟩ 8) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨1,-1⟩ 6))))
private theorem c_133 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-950272) (229376) (32768) (32768) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_134 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-950272) (229376) (32768) (32768) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitX2 t_133 t_134
private theorem c_135 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-950272) (229376) (32768) (32768) t_135 = true := combine_splitX2 (by decide) c_133 c_134
private def t_136 : TwoVarTree := .splitY2 t_132 t_135
private theorem c_136 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (229376) (32768) (32768) t_136 = true := combine_splitY2 (by decide) c_132 c_135
private def t_137 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,86⟩ ⟨128,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨16,59⟩ ⟨194,8⟩ ⟨0,1⟩ 2)) (.leaf ⟨4,12⟩ ⟨176,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,23⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨5,10⟩ ⟨124,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨-11,90⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,17⟩ ⟨196,0⟩ ⟨1,0⟩ 4)))
private theorem c_137 : checkTwoVarTree true (475136) (860160) (16384) (8192) (-950272) (229376) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨11,62⟩ ⟨212,8⟩ ⟨0,1⟩ 3) (.leaf ⟨0,10⟩ ⟨206,48⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 7) (.leaf ⟨0,7⟩ ⟨198,48⟩ ⟨1,0⟩ 3)))
private theorem c_138 : checkTwoVarTree true (475136) (876544) (16384) (8192) (-950272) (229376) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitY2 t_137 t_138
private theorem c_139 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-950272) (229376) (32768) (32768) t_139 = true := combine_splitY2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨10,63⟩ ⟨120,-16⟩ ⟨0,0⟩ 7) (.leaf ⟨2,13⟩ ⟨184,48⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨7,11⟩ ⟨152,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨7,11⟩ ⟨172,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨2,9⟩ ⟨176,48⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))
private theorem c_140 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-950272) (229376) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-950272) (229376) (32768) (32768) t_141 = true := combine_splitX2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨216,80⟩ ⟨1,0⟩ 3)))
private theorem c_142 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-950272) (229376) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitY2 t_141 t_142
private theorem c_143 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-950272) (229376) (32768) (32768) t_143 = true := combine_splitY2 (by decide) c_141 c_142
private def t_144 : TwoVarTree := .splitX2 t_136 t_143
private theorem c_144 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-950272) (229376) (32768) (32768) t_144 = true := combine_splitX2 (by decide) c_136 c_143
private def t_145 : TwoVarTree := .splitY2 t_127 t_144
private theorem c_145 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-950272) (229376) (32768) (32768) t_145 = true := combine_splitY2 (by decide) c_127 c_144
private def t_146 : TwoVarTree := .splitX3 t_116 t_145
private theorem c_146 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (229376) (65536) (32768) t_146 = true := combine_splitX3 (by decide) c_116 c_145
private def t_147 : TwoVarTree := .splitY3 t_101 t_146
private theorem c_147 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (196608) (65536) (65536) t_147 = true := combine_splitY3 (by decide) c_101 c_146
private def t_148 : TwoVarTree := .splitX2 t_42 t_147
private theorem c_148 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-983040) (196608) (65536) (65536) t_148 = true := combine_splitX2 (by decide) c_42 c_147

def s3_tree_193 : TwoVarTree := t_148
theorem s3_cert_193 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-983040) (196608) (65536) (65536) s3_tree_193 = true := c_148

end DualSmale
