import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-1015808) (294912) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-950272) (294912) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨124,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨0,5⟩ ⟨122,-16⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,7⟩ ⟨128,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨2,6⟩ ⟨136,-16⟩ ⟨1,-2⟩ 5))))) (.splitY2 (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 8)) (.splitX2 (.leaf ⟨1,3⟩ ⟨134,-30⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,6⟩ ⟨156,10⟩ ⟨1,0⟩ 3))))))
private theorem c_2 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (278528) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,8⟩ ⟨136,-16⟩ ⟨1,-2⟩ 4)))) .skip) (.splitY2 .skip (.splitX2 (.leaf ⟨0,5⟩ ⟨120,-16⟩ ⟨1,-1⟩ 7) (.leaf ⟨7,27⟩ ⟨160,-52⟩ ⟨1,0⟩ 3))))))
private theorem c_3 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (311296) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (294912) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨2,9⟩ ⟨144,6⟩ ⟨1,0⟩ 4))) .skip) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨122,30⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨144,8⟩ ⟨1,0⟩ 5)))))
private theorem c_5 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-966656) (278528) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-10,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 (.leaf ⟨-3,61⟩ ⟨80,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨2,7⟩ ⟨136,0⟩ ⟨1,0⟩ 4))))
private theorem c_6 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-933888) (278528) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,6⟩ ⟨132,4⟩ ⟨1,0⟩ 4) (.leaf ⟨-3,43⟩ ⟨64,-2⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,7⟩ ⟨144,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨-1,12⟩ ⟨132,0⟩ ⟨1,-1⟩ 4))) (.splitY2 (.leaf ⟨2,91⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,10⟩ ⟨166,-18⟩ ⟨1,-1⟩ 5)))
private theorem c_7 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-933888) (278528) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-933888) (278528) (16384) (16384) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (278528) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨160,16⟩ ⟨1,0⟩ 2))))) .skip)))
private theorem c_10 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-966656) (311296) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨2,9⟩ ⟨128,8⟩ ⟨1,0⟩ 4))) .skip))
private theorem c_11 : checkTwoVarTree true (360448) (868352) (32768) (16384) (-933888) (311296) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨78,0⟩ ⟨1,-1⟩ 6) .skip)) (.splitY2 .skip (.leaf ⟨-11,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,7⟩ ⟨128,-8⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,4⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,7⟩ ⟨120,0⟩ ⟨1,-1⟩ 5)))
private theorem c_12 : checkTwoVarTree true (344064) (901120) (16384) (16384) (-933888) (311296) (16384) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-2,87⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,7⟩ ⟨152,20⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨1,7⟩ ⟨152,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,4⟩ ⟨126,0⟩ ⟨1,-1⟩ 4)))
private theorem c_13 : checkTwoVarTree true (376832) (901120) (16384) (16384) (-933888) (311296) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (360448) (901120) (32768) (16384) (-933888) (311296) (16384) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-933888) (311296) (16384) (16384) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX3 t_10 t_15
private theorem c_16 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (311296) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitY3 t_9 t_16
private theorem c_17 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (294912) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitX2 t_4 t_17
private theorem c_18 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-950272) (294912) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_4 c_17
private def t_19 : TwoVarTree := .splitY2 t_1 t_18
private theorem c_19 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-950272) (294912) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_1 c_18
private def t_20 : TwoVarTree := .splitX3 t_0 t_19
private theorem c_20 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (294912) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_0 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-1015808) (360448) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree true (327680) (819200) (65536) (32768) (-950272) (360448) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,11⟩ ⟨134,-16⟩ ⟨1,-1⟩ 4))) .skip)))) .skip)
private theorem c_23 : checkTwoVarTree true (294912) (884736) (32768) (32768) (-950272) (360448) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,5⟩ ⟨136,-16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-7,22⟩ ⟨154,44⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨112,-16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨4,37⟩ ⟨204,-2⟩ ⟨1,1⟩ 3)) (.splitX2 (.leaf ⟨1,7⟩ ⟨122,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,5⟩ ⟨126,0⟩ ⟨1,-1⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-9,61⟩ ⟨132,-4⟩ ⟨0,0⟩ 5)))) .skip) (.splitY2 .skip (.leaf ⟨0,17⟩ ⟨130,0⟩ ⟨1,0⟩ 3))))))
private theorem c_24 : checkTwoVarTree true (360448) (884736) (32768) (32768) (-950272) (360448) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (327680) (884736) (65536) (32768) (-950272) (360448) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-950272) (360448) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (360448) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY3 t_20 t_27
private theorem c_28 : checkTwoVarTree true (327680) (851968) (65536) (65536) (-983040) (327680) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-1015808) (294912) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨136,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨144,8⟩ ⟨1,0⟩ 4)))))) .skip)
private theorem c_30 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-1015808) (294912) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨-8,35⟩ ⟨174,76⟩ ⟨0,1⟩ 3) (.leaf ⟨2,4⟩ ⟨136,8⟩ ⟨1,0⟩ 8))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,4⟩ ⟨148,0⟩ ⟨1,0⟩ 3))))))
private theorem c_31 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-1015808) (294912) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,4⟩ ⟨154,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨140,0⟩ ⟨1,0⟩ 4))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨2,5⟩ ⟨152,0⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨170,32⟩ ⟨1,0⟩ 7)))
private theorem c_32 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-1015808) (294912) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-1015808) (294912) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-1015808) (294912) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-1015808) (294912) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨2,105⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨3,22⟩ ⟨136,0⟩ ⟨1,0⟩ 8)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨-2,39⟩ ⟨212,76⟩ ⟨1,1⟩ 7)))))))
private theorem c_36 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-950272) (294912) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨8,67⟩ ⟨186,18⟩ ⟨0,1⟩ 4)) .skip) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨7,14⟩ ⟨136,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨1,0⟩ 5))) (.splitY2 (.leaf ⟨5,24⟩ ⟨136,0⟩ ⟨1,0⟩ 4) (.leaf ⟨7,12⟩ ⟨146,-8⟩ ⟨1,0⟩ 3))))))
private theorem c_37 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-966656) (278528) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,77⟩ ⟨160,20⟩ ⟨0,1⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨21,124⟩ ⟨144,-10⟩ ⟨0,0⟩ 5)) (.leaf ⟨64,0⟩ ⟨-1,-64⟩ ⟨0,0⟩ 4)))
private theorem c_38 : checkTwoVarTree true (491520) (802816) (32768) (16384) (-933888) (278528) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-17,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-2,109⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨6,13⟩ ⟨136,0⟩ ⟨1,0⟩ 5) (.leaf ⟨6,13⟩ ⟨152,0⟩ ⟨1,0⟩ 3))) (.splitY2 (.leaf ⟨11,87⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_39 : checkTwoVarTree true (491520) (835584) (32768) (16384) (-933888) (278528) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-933888) (278528) (16384) (16384) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (278528) (32768) (16384) t_41 = true := combine_splitX3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,12⟩ ⟨136,0⟩ ⟨1,0⟩ 3)))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,12⟩ ⟨132,0⟩ ⟨1,0⟩ 3)))))))
private theorem c_42 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-966656) (311296) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨52,8⟩ ⟨13,-66⟩ ⟨0,0⟩ 4)) (.leaf ⟨19,55⟩ ⟨218,10⟩ ⟨1,1⟩ 3)))) (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨7,19⟩ ⟨132,0⟩ ⟨1,0⟩ 4))) (.splitX2 (.leaf ⟨7,16⟩ ⟨138,-10⟩ ⟨1,0⟩ 5) (.leaf ⟨9,16⟩ ⟨148,-4⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨5,66⟩ ⟨166,16⟩ ⟨0,1⟩ 3) (.leaf ⟨9,20⟩ ⟨152,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))))
private theorem c_43 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-933888) (311296) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (311296) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_41 t_44
private theorem c_45 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (294912) (32768) (32768) t_45 = true := combine_splitY3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitX2 t_36 t_45
private theorem c_46 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-950272) (294912) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_36 c_45
private def t_47 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨-12,61⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,53⟩ ⟨72,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-14,89⟩ ⟨128,0⟩ ⟨0,0⟩ 5)))
private theorem c_47 : checkTwoVarTree true (409600) (868352) (16384) (16384) (-950272) (278528) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨5,12⟩ ⟨148,4⟩ ⟨1,0⟩ 7) (.leaf ⟨6,13⟩ ⟨160,0⟩ ⟨1,0⟩ 3))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,9⟩ ⟨126,12⟩ ⟨1,0⟩ 5)) (.splitY2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨2,5⟩ ⟨144,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨2,13⟩ ⟨176,24⟩ ⟨1,0⟩ 5)))
private theorem c_48 : checkTwoVarTree true (442368) (868352) (16384) (16384) (-950272) (278528) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-950272) (278528) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,10⟩ ⟨142,0⟩ ⟨1,0⟩ 3))))) (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,12⟩ ⟨132,0⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨2,7⟩ ⟨136,0⟩ ⟨1,0⟩ 4) (.leaf ⟨4,8⟩ ⟨144,4⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨4,10⟩ ⟨132,0⟩ ⟨1,0⟩ 4) (.leaf ⟨6,12⟩ ⟨144,4⟩ ⟨1,0⟩ 3)) (.leaf ⟨5,14⟩ ⟨154,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨6,13⟩ ⟨176,-4⟩ ⟨1,0⟩ 7))))
private theorem c_50 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-950272) (311296) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-950272) (294912) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨130,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨128,8⟩ ⟨1,0⟩ 7)) (.leaf ⟨1,7⟩ ⟨182,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,7⟩ ⟨136,-2⟩ ⟨1,0⟩ 3))) (.leaf ⟨3,9⟩ ⟨168,16⟩ ⟨1,0⟩ 5)))
private theorem c_52 : checkTwoVarTree true (409600) (892928) (16384) (8192) (-950272) (294912) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,6⟩ ⟨146,16⟩ ⟨1,0⟩ 3) (.leaf ⟨1,2⟩ ⟨152,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,5⟩ ⟨212,52⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨140,8⟩ ⟨1,0⟩ 4) (.leaf ⟨1,3⟩ ⟨144,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,4⟩ ⟨204,32⟩ ⟨1,0⟩ 3)))
private theorem c_53 : checkTwoVarTree true (409600) (909312) (16384) (8192) (-950272) (294912) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (409600) (901120) (16384) (16384) (-950272) (294912) (32768) (32768) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨2,5⟩ ⟨144,8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,16⟩ ⟨160,32⟩ ⟨1,0⟩ 3)) (.leaf ⟨2,5⟩ ⟨204,28⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨3,8⟩ ⟨136,10⟩ ⟨1,0⟩ 5) (.leaf ⟨3,8⟩ ⟨148,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨2,5⟩ ⟨200,12⟩ ⟨1,0⟩ 3)))
private theorem c_55 : checkTwoVarTree true (442368) (892928) (16384) (8192) (-950272) (294912) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.leaf ⟨0,9⟩ ⟨182,32⟩ ⟨1,0⟩ 7) (.splitX3 (.leaf ⟨2,5⟩ ⟨164,20⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨180,0⟩ ⟨1,-1⟩ 3)))
private theorem c_56 : checkTwoVarTree true (442368) (909312) (16384) (8192) (-950272) (294912) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (442368) (901120) (16384) (16384) (-950272) (294912) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-950272) (294912) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitY2 t_51 t_58
private theorem c_59 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (294912) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_51 c_58
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨7,12⟩ ⟨124,-4⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨6,16⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨7,11⟩ ⟨140,-8⟩ ⟨1,0⟩ 3))) (.leaf ⟨4,13⟩ ⟨168,16⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,13⟩ ⟨140,-14⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_60 : checkTwoVarTree true (475136) (860160) (16384) (8192) (-950272) (294912) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨152,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨2,9⟩ ⟨202,40⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨4,8⟩ ⟨136,0⟩ ⟨1,0⟩ 6) (.leaf ⟨6,12⟩ ⟨152,-2⟩ ⟨1,0⟩ 4)) (.leaf ⟨4,11⟩ ⟨202,28⟩ ⟨1,0⟩ 3)))
private theorem c_61 : checkTwoVarTree true (475136) (876544) (16384) (8192) (-950272) (294912) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-950272) (294912) (32768) (32768) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,60⟩ ⟨200,16⟩ ⟨0,1⟩ 5) (.leaf ⟨3,13⟩ ⟨188,40⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨2,39⟩ ⟨160,44⟩ ⟨0,1⟩ 3) (.leaf ⟨7,13⟩ ⟨158,-2⟩ ⟨1,0⟩ 4)) (.leaf ⟨7,15⟩ ⟨206,10⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_63 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-950272) (294912) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-950272) (294912) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨5,26⟩ ⟨218,56⟩ ⟨1,1⟩ 2) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨1,-1⟩ 7))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨1,4⟩ ⟨208,76⟩ ⟨1,0⟩ 4)))
private theorem c_65 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-950272) (294912) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-950272) (294912) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_59 t_66
private theorem c_67 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-950272) (294912) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_59 c_66
private def t_68 : TwoVarTree := .splitY2 t_46 t_67
private theorem c_68 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-950272) (294912) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_46 c_67
private def t_69 : TwoVarTree := .splitX3 t_35 t_68
private theorem c_69 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (294912) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_35 c_68
private def t_70 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨2,5⟩ ⟨160,32⟩ ⟨1,0⟩ 4)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,8⟩ ⟨176,16⟩ ⟨1,0⟩ 4)) .skip) (.leaf ⟨3,5⟩ ⟨214,14⟩ ⟨1,0⟩ 3))))))
private theorem c_70 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-1015808) (360448) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (425984) (819200) (32768) (32768) (-950272) (360448) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨6,15⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨5,17⟩ ⟨136,4⟩ ⟨1,0⟩ 5))) (.splitY2 (.splitX2 (.leaf ⟨-11,59⟩ ⟨160,38⟩ ⟨0,1⟩ 4) (.splitY2 (.leaf ⟨15,20⟩ ⟨158,-40⟩ ⟨1,0⟩ 3) (.leaf ⟨6,18⟩ ⟨150,4⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨6,18⟩ ⟨156,2⟩ ⟨1,0⟩ 4) (.leaf ⟨6,16⟩ ⟨166,16⟩ ⟨1,0⟩ 4))))))
private theorem c_72 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (344064) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,15⟩ ⟨144,0⟩ ⟨1,0⟩ 4))) (.splitX2 (.leaf ⟨7,14⟩ ⟨142,-2⟩ ⟨1,0⟩ 8) (.leaf ⟨8,12⟩ ⟨156,2⟩ ⟨1,0⟩ 5))))))
private theorem c_73 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (376832) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (491520) (819200) (32768) (32768) (-950272) (360448) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_71 t_74
private theorem c_75 : checkTwoVarTree true (458752) (819200) (65536) (32768) (-950272) (360448) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨152,0⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨-1,13⟩ ⟨164,28⟩ ⟨1,0⟩ 5)))) (.splitY2 (.splitX2 .skip (.leaf ⟨3,8⟩ ⟨144,4⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨2,6⟩ ⟨140,24⟩ ⟨1,0⟩ 3) (.leaf ⟨1,28⟩ ⟨218,34⟩ ⟨1,1⟩ 2)))))
private theorem c_76 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-966656) (344064) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨2,15⟩ ⟨128,8⟩ ⟨1,0⟩ 5) (.leaf ⟨3,10⟩ ⟨132,10⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨4,12⟩ ⟨132,8⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨4,16⟩ ⟨136,0⟩ ⟨1,0⟩ 3) (.leaf ⟨4,12⟩ ⟨148,4⟩ ⟨1,0⟩ 3))) (.leaf ⟨2,35⟩ ⟨218,42⟩ ⟨1,1⟩ 3)))
private theorem c_77 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-933888) (344064) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨2,9⟩ ⟨148,4⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨116,-4⟩ ⟨1,-1⟩ 5)) (.leaf ⟨3,12⟩ ⟨172,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,3⟩ ⟨188,18⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨2,8⟩ ⟨164,40⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨176,0⟩ ⟨1,-1⟩ 4)))
private theorem c_78 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-933888) (344064) (16384) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-933888) (344064) (16384) (16384) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX3 t_76 t_79
private theorem c_80 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (344064) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_76 c_79
private def t_81 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨4,21⟩ ⟨218,26⟩ ⟨1,1⟩ 3) (.leaf ⟨2,4⟩ ⟨112,-4⟩ ⟨1,-1⟩ 5)))))
private theorem c_81 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-966656) (376832) (16384) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,33⟩ ⟨218,24⟩ ⟨1,1⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨5,38⟩ ⟨218,8⟩ ⟨1,1⟩ 2) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,-1⟩ 4))))))
private theorem c_82 : checkTwoVarTree true (425984) (868352) (32768) (16384) (-933888) (376832) (16384) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,3⟩ ⟨122,-8⟩ ⟨1,-1⟩ 3) .skip)) (.splitY2 (.leaf ⟨2,7⟩ ⟨128,-16⟩ ⟨1,-1⟩ 7) (.leaf ⟨4,7⟩ ⟨152,-32⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨2,7⟩ ⟨162,14⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨-1,31⟩ ⟨218,40⟩ ⟨1,1⟩ 5))
private theorem c_83 : checkTwoVarTree true (425984) (901120) (32768) (16384) (-933888) (376832) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-933888) (376832) (16384) (16384) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX3 t_81 t_84
private theorem c_85 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (376832) (32768) (16384) t_85 = true := combine_splitX3 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitY3 t_80 t_85
private theorem c_86 : checkTwoVarTree true (425984) (884736) (32768) (32768) (-950272) (360448) (32768) (32768) t_86 = true := combine_splitY3 (by decide) c_80 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨5,16⟩ ⟨156,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨6,14⟩ ⟨158,10⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨4,14⟩ ⟨140,0⟩ ⟨1,0⟩ 5) (.leaf ⟨5,12⟩ ⟨148,4⟩ ⟨1,0⟩ 4))))
private theorem c_87 : checkTwoVarTree true (475136) (860160) (16384) (8192) (-950272) (360448) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨4,11⟩ ⟨142,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨7,13⟩ ⟨200,2⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,12⟩ ⟨166,16⟩ ⟨1,0⟩ 2) (.splitX3 .skip (.leaf ⟨2,8⟩ ⟨168,34⟩ ⟨1,0⟩ 2))) (.leaf ⟨2,8⟩ ⟨160,34⟩ ⟨1,0⟩ 3)) (.leaf ⟨6,13⟩ ⟨194,0⟩ ⟨1,0⟩ 3))))
private theorem c_88 : checkTwoVarTree true (475136) (876544) (16384) (8192) (-950272) (360448) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (475136) (868352) (16384) (16384) (-950272) (360448) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,9⟩ ⟨128,8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨2,12⟩ ⟨172,32⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨6,12⟩ ⟨168,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨7,12⟩ ⟨180,10⟩ ⟨1,0⟩ 3))))
private theorem c_90 : checkTwoVarTree true (507904) (860160) (16384) (8192) (-950272) (360448) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨6,9⟩ ⟨152,0⟩ ⟨1,0⟩ 3) (.leaf ⟨4,10⟩ ⟨162,16⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨1,4⟩ ⟨148,-8⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨108,0⟩ ⟨1,-1⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨4,8⟩ ⟨142,16⟩ ⟨1,0⟩ 3) (.leaf ⟨6,9⟩ ⟨174,-6⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨3,8⟩ ⟨144,-4⟩ ⟨1,-1⟩ 8) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨1,-1⟩ 4))))
private theorem c_91 : checkTwoVarTree true (507904) (876544) (16384) (8192) (-950272) (360448) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (507904) (868352) (16384) (16384) (-950272) (360448) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX2 t_89 t_92
private theorem c_93 : checkTwoVarTree true (491520) (868352) (32768) (16384) (-950272) (360448) (32768) (32768) t_93 = true := combine_splitX2 (by decide) c_89 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨3,8⟩ ⟨154,16⟩ ⟨1,0⟩ 4) (.leaf ⟨4,8⟩ ⟨164,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨6,41⟩ ⟨120,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨132,-40⟩ ⟨1,-1⟩ 5) (.leaf ⟨4,8⟩ ⟨170,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨6,37⟩ ⟨218,6⟩ ⟨1,1⟩ 2)))
private theorem c_94 : checkTwoVarTree true (475136) (892928) (16384) (8192) (-950272) (360448) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨2,8⟩ ⟨172,48⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨218,88⟩ ⟨1,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨3,4⟩ ⟨144,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨2,3⟩ ⟨130,-2⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,6⟩ ⟨206,76⟩ ⟨1,0⟩ 3)))
private theorem c_95 : checkTwoVarTree true (475136) (909312) (16384) (8192) (-950272) (360448) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (475136) (901120) (16384) (16384) (-950272) (360448) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,9⟩ ⟨206,14⟩ ⟨1,0⟩ 7) (.splitX3 (.leaf ⟨0,8⟩ ⟨188,32⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,3⟩ ⟨218,66⟩ ⟨1,0⟩ 4))
private theorem c_97 : checkTwoVarTree true (507904) (901120) (16384) (16384) (-950272) (360448) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX2 t_96 t_97
private theorem c_98 : checkTwoVarTree true (491520) (901120) (32768) (16384) (-950272) (360448) (32768) (32768) t_98 = true := combine_splitX2 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY2 t_93 t_98
private theorem c_99 : checkTwoVarTree true (491520) (884736) (32768) (32768) (-950272) (360448) (32768) (32768) t_99 = true := combine_splitY2 (by decide) c_93 c_98
private def t_100 : TwoVarTree := .splitX2 t_86 t_99
private theorem c_100 : checkTwoVarTree true (458752) (884736) (65536) (32768) (-950272) (360448) (32768) (32768) t_100 = true := combine_splitX2 (by decide) c_86 c_99
private def t_101 : TwoVarTree := .splitY2 t_75 t_100
private theorem c_101 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-950272) (360448) (32768) (32768) t_101 = true := combine_splitY2 (by decide) c_75 c_100
private def t_102 : TwoVarTree := .splitX3 t_70 t_101
private theorem c_102 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (360448) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_70 c_101
private def t_103 : TwoVarTree := .splitY3 t_69 t_102
private theorem c_103 : checkTwoVarTree true (458752) (851968) (65536) (65536) (-983040) (327680) (65536) (65536) t_103 = true := combine_splitY3 (by decide) c_69 c_102
private def t_104 : TwoVarTree := .splitX2 t_28 t_103
private theorem c_104 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-983040) (327680) (65536) (65536) t_104 = true := combine_splitX2 (by decide) c_28 c_103

def s3_tree_210 : TwoVarTree := t_104
theorem s3_cert_210 : checkTwoVarTree true (393216) (851968) (131072) (65536) (-983040) (327680) (65536) (65536) s3_tree_210 = true := c_104

end DualSmale
