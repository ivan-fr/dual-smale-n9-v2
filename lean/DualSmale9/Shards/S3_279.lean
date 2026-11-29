import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-360448) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.leaf ⟨128,0⟩ ⟨-9,-28⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-1,12⟩ ⟨132,-4⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) .skip)))))))
private theorem c_1 : checkTwoVarTree true (32768) (868352) (32768) (16384) (-360448) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,12⟩ ⟨158,-8⟩ ⟨0,0⟩ 5)) (.leaf ⟨-1,8⟩ ⟨148,-28⟩ ⟨0,0⟩ 3))
private theorem c_2 : checkTwoVarTree true (16384) (892928) (16384) (8192) (-360448) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitY3 (.leaf ⟨-1,12⟩ ⟨164,-8⟩ ⟨0,0⟩ 4) .skip))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨16,-2⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨0,1⟩ ⟨16,-2⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,12⟩ ⟨164,-16⟩ ⟨0,0⟩ 4))))
private theorem c_3 : checkTwoVarTree true (16384) (892928) (16384) (8192) (-360448) (835584) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (16384) (892928) (16384) (8192) (-360448) (819200) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨-1,4⟩ ⟨138,4⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨110,-8⟩ ⟨1,0⟩ 3) (.splitY2 (.leaf ⟨-1,12⟩ ⟨172,-8⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,12⟩ ⟨204,-24⟩ ⟨0,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨32,-1⟩ ⟨0,0⟩ 3)))
private theorem c_5 : checkTwoVarTree true (16384) (909312) (16384) (8192) (-360448) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (16384) (901120) (16384) (16384) (-360448) (819200) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,12⟩ ⟨152,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_7 : checkTwoVarTree true (49152) (892928) (16384) (8192) (-360448) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨-1,6⟩ ⟨76,-4⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))))
private theorem c_8 : checkTwoVarTree true (49152) (892928) (16384) (8192) (-360448) (835584) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (49152) (892928) (16384) (8192) (-360448) (819200) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨0,1⟩ ⟨31,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨0,1⟩ ⟨16,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨0,2⟩ ⟨57,0⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (49152) (909312) (16384) (8192) (-360448) (819200) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (49152) (901120) (16384) (16384) (-360448) (819200) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (32768) (901120) (32768) (16384) (-360448) (819200) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitY2 t_1 t_12
private theorem c_13 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-360448) (819200) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_1 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 (.leaf ⟨32,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,-5⟩ 4) (.leaf ⟨128,0⟩ ⟨-11,-54⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨-11,-51⟩ ⟨0,0⟩ 4)))
private theorem c_14 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-360448) (802816) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨16,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,12⟩ ⟨88,-8⟩ ⟨0,0⟩ 6)) .skip) (.splitY3 (.leaf ⟨-1,12⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip))))))
private theorem c_15 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-360448) (835584) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-360448) (819200) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨-1,12⟩ ⟨140,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,3⟩ ⟨82,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_17 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-360448) (819200) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨12,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨28,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,3⟩ ⟨32,-2⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,3⟩ ⟨48,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 6)))
private theorem c_18 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-360448) (819200) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-360448) (819200) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-360448) (819200) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .splitX2 t_13 t_20
private theorem c_21 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-360448) (819200) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_13 c_20
private def t_22 : TwoVarTree := .splitY2 t_0 t_21
private theorem c_22 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-360448) (819200) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_0 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-294912) (819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 .skip (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,12⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,12⟩ ⟨152,-18⟩ ⟨0,0⟩ 3))))
private theorem c_24 : checkTwoVarTree true (16384) (868352) (16384) (16384) (-294912) (819200) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitY3 (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,12⟩ ⟨126,-10⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨-1,6⟩ ⟨66,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,11⟩ ⟨100,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,6⟩ ⟨76,0⟩ ⟨0,0⟩ 4))))
private theorem c_25 : checkTwoVarTree true (49152) (868352) (16384) (16384) (-294912) (819200) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (32768) (868352) (32768) (16384) (-294912) (819200) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,4⟩ ⟨128,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨70,-9⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨-1,6⟩ ⟨152,-32⟩ ⟨0,0⟩ 2) (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,5⟩ ⟨148,-20⟩ ⟨0,0⟩ 4)))
private theorem c_27 : checkTwoVarTree true (32768) (901120) (32768) (16384) (-294912) (819200) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-294912) (819200) (32768) (32768) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 .skip (.splitY3 (.leaf ⟨-1,12⟩ ⟨128,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,12⟩ ⟨116,-12⟩ ⟨0,0⟩ 3))))
private theorem c_29 : checkTwoVarTree true (81920) (868352) (16384) (16384) (-294912) (819200) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-2,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.splitY3 (.leaf ⟨-1,12⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip))) (.leaf ⟨-2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨0,1⟩ ⟨10,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨49,-5⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,12⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,6⟩ ⟨65,-5⟩ ⟨0,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (114688) (868352) (16384) (16384) (-294912) (819200) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-294912) (819200) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨36,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,12⟩ ⟨160,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,12⟩ ⟨208,-72⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 8) (.leaf ⟨0,4⟩ ⟨82,-19⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-294912) (819200) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-294912) (819200) (32768) (32768) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-294912) (819200) (32768) (32768) t_34 = true := combine_splitX2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := .splitY2 t_23 t_34
private theorem c_35 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-294912) (819200) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_23 c_34
private def t_36 : TwoVarTree := .splitX3 t_22 t_35
private theorem c_36 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-327680) (819200) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_22 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-360448) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨65,-10⟩ ⟨0,0⟩ 5) (.leaf ⟨0,4⟩ ⟨71,-4⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,4⟩ ⟨61,-8⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitY3 (.leaf ⟨-1,6⟩ ⟨110,-16⟩ ⟨0,0⟩ 2) .skip))))))) .skip)
private theorem c_38 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-360448) (884736) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨102,-8⟩ ⟨0,-1⟩ 4)))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨37,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,12⟩ ⟨136,-16⟩ ⟨0,0⟩ 6)))))) .skip)
private theorem c_39 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-360448) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-360448) (884736) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-360448) (884736) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .skip
private theorem c_42 : checkTwoVarTree true (65536) (819200) (65536) (32768) (-294912) (884736) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree true (32768) (868352) (32768) (16384) (-294912) (868352) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨-1,12⟩ ⟨170,-32⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,12⟩ ⟨160,-32⟩ ⟨0,0⟩ 7))) (.splitX3 (.leaf ⟨0,2⟩ ⟨55,-2⟩ ⟨0,0⟩ 6) (.leaf ⟨0,2⟩ ⟨72,-7⟩ ⟨0,0⟩ 3)))
private theorem c_44 : checkTwoVarTree true (16384) (901120) (16384) (16384) (-294912) (868352) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨-1,12⟩ ⟨178,-32⟩ ⟨0,0⟩ 3) .skip)) (.leaf ⟨-1,12⟩ ⟨132,-2⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,6⟩ ⟨64,0⟩ ⟨0,0⟩ 8)) (.splitX3 (.leaf ⟨0,2⟩ ⟨38,-7⟩ ⟨0,0⟩ 6) (.leaf ⟨0,2⟩ ⟨67,-4⟩ ⟨0,0⟩ 3)))
private theorem c_45 : checkTwoVarTree true (49152) (901120) (16384) (16384) (-294912) (868352) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (32768) (901120) (32768) (16384) (-294912) (868352) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-294912) (868352) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-294912) (901120) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (32768) (884736) (32768) (32768) (-294912) (884736) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨-1,11⟩ ⟨100,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_50 : checkTwoVarTree true (98304) (868352) (32768) (16384) (-294912) (868352) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,12⟩ ⟨124,-2⟩ ⟨0,0⟩ 6) (.leaf ⟨0,3⟩ ⟨32,-2⟩ ⟨0,0⟩ 8)) (.splitX2 (.leaf ⟨-1,12⟩ ⟨140,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨35,-5⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,12⟩ ⟨204,-64⟩ ⟨0,0⟩ 3)))
private theorem c_51 : checkTwoVarTree true (81920) (901120) (16384) (16384) (-294912) (868352) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 8)) (.splitX3 (.leaf ⟨0,3⟩ ⟨43,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨20,-4⟩ ⟨0,0⟩ 3)))
private theorem c_52 : checkTwoVarTree true (114688) (901120) (16384) (16384) (-294912) (868352) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (98304) (901120) (32768) (16384) (-294912) (868352) (32768) (16384) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY2 t_50 t_53
private theorem c_54 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-294912) (868352) (32768) (16384) t_54 = true := combine_splitY2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨34,-3⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨71,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,12⟩ ⟨156,-20⟩ ⟨0,0⟩ 6))))))
private theorem c_55 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-294912) (901120) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (98304) (884736) (32768) (32768) (-294912) (884736) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_49 t_56
private theorem c_57 : checkTwoVarTree true (65536) (884736) (65536) (32768) (-294912) (884736) (32768) (32768) t_57 = true := combine_splitX2 (by decide) c_49 c_56
private def t_58 : TwoVarTree := .splitY2 t_42 t_57
private theorem c_58 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-294912) (884736) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_42 c_57
private def t_59 : TwoVarTree := .splitX3 t_41 t_58
private theorem c_59 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-327680) (884736) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_41 c_58
private def t_60 : TwoVarTree := .splitY3 t_36 t_59
private theorem c_60 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-327680) (851968) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_36 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (163840) (819200) (32768) (32768) (-360448) (819200) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 2) (.leaf ⟨1,41⟩ ⟨148,-16⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨-2,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,49⟩ ⟨148,4⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨5,40⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-11,41⟩ ⟨168,36⟩ ⟨0,0⟩ 3)))))
private theorem c_62 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-360448) (802816) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨2,39⟩ ⟨144,-16⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitX2 (.leaf ⟨-4,39⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-1,39⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))))
private theorem c_63 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-360448) (835584) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-360448) (819200) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-360448) (819200) (32768) (32768) t_65 = true := combine_splitX2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree true (163840) (819200) (32768) (32768) (-294912) (819200) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree true (229376) (802816) (32768) (16384) (-294912) (819200) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 .skip (.splitY3 (.leaf ⟨1,21⟩ ⟨96,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,5⟩ ⟨16,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,20⟩ ⟨74,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨48,0⟩ ⟨-29,-199⟩ ⟨0,0⟩ 5))))
private theorem c_68 : checkTwoVarTree true (212992) (835584) (16384) (16384) (-294912) (819200) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨24,0⟩ ⟨1,-64⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨-27,-125⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-27,-125⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨38,0⟩ ⟨1,-200⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨2,39⟩ ⟨158,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨0,23⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,23⟩ ⟨118,-16⟩ ⟨0,0⟩ 4))))
private theorem c_69 : checkTwoVarTree true (245760) (835584) (16384) (16384) (-294912) (819200) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (229376) (835584) (32768) (16384) (-294912) (819200) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (229376) (819200) (32768) (32768) (-294912) (819200) (32768) (32768) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitX2 t_66 t_71
private theorem c_72 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-294912) (819200) (32768) (32768) t_72 = true := combine_splitX2 (by decide) c_66 c_71
private def t_73 : TwoVarTree := .splitX3 t_65 t_72
private theorem c_73 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-327680) (819200) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_65 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨0,41⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨-1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_74 : checkTwoVarTree true (147456) (860160) (16384) (8192) (-360448) (819200) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.leaf ⟨-1,24⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨126,-12⟩ ⟨-1,-5⟩ 4)) (.splitY2 .skip (.leaf ⟨0,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨-1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,12⟩ ⟨73,-8⟩ ⟨0,0⟩ 5))))
private theorem c_75 : checkTwoVarTree true (147456) (876544) (16384) (8192) (-360448) (819200) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (147456) (868352) (16384) (16384) (-360448) (819200) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,23⟩ ⟨108,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,41⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,12⟩ ⟨58,-12⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,23⟩ ⟨136,-8⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨-1,23⟩ ⟨138,0⟩ ⟨3,-8⟩ 2) .skip) (.leaf ⟨-2,23⟩ ⟨138,0⟩ ⟨3,-8⟩ 3)))))
private theorem c_77 : checkTwoVarTree true (180224) (860160) (16384) (8192) (-360448) (819200) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY3 (.leaf ⟨1,24⟩ ⟨158,-18⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,23⟩ ⟨136,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨-2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨1,24⟩ ⟨148,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,12⟩ ⟨78,-4⟩ ⟨0,0⟩ 3))))
private theorem c_78 : checkTwoVarTree true (180224) (876544) (16384) (8192) (-360448) (819200) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (180224) (868352) (16384) (16384) (-360448) (819200) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitX2 t_76 t_79
private theorem c_80 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-360448) (819200) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,3⟩ ⟨18,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,23⟩ ⟨124,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,23⟩ ⟨134,-16⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,1⟩ ⟨12,-2⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,24⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,6⟩ ⟨41,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,6⟩ ⟨53,-12⟩ ⟨0,0⟩ 3))))
private theorem c_81 : checkTwoVarTree true (147456) (868352) (16384) (16384) (-294912) (819200) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨76,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,23⟩ ⟨118,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,23⟩ ⟨126,-10⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,12⟩ ⟨72,-16⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨1,12⟩ ⟨166,-18⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨98,-16⟩ ⟨0,0⟩ 6)))
private theorem c_82 : checkTwoVarTree true (180224) (868352) (16384) (16384) (-294912) (819200) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-294912) (819200) (32768) (32768) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-327680) (819200) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,6⟩ ⟨63,-10⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,12⟩ ⟨166,-16⟩ ⟨-2,-5⟩ 4) (.leaf ⟨0,12⟩ ⟨108,4⟩ ⟨3,-6⟩ 4)) (.leaf ⟨0,3⟩ ⟨31,-1⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,2⟩ ⟨41,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨37,-4⟩ ⟨0,0⟩ 5)))
private theorem c_85 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-360448) (819200) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨128,-24⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨23,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,16⟩ ⟨200,-16⟩ ⟨1,-9⟩ 3)) (.leaf ⟨1,12⟩ ⟨140,-2⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,12⟩ ⟨134,-20⟩ ⟨0,0⟩ 7))
private theorem c_86 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-360448) (819200) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-360448) (819200) (32768) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨35,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,12⟩ ⟨154,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨66,-1⟩ ⟨0,0⟩ 3)))
private theorem c_88 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-294912) (819200) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-327680) (819200) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY2 t_84 t_89
private theorem c_90 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-327680) (819200) (65536) (32768) t_90 = true := combine_splitY2 (by decide) c_84 c_89
private def t_91 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨-3,-64⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,22⟩ ⟨156,-16⟩ ⟨1,-6⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,5⟩ ⟨16,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,23⟩ ⟨108,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,23⟩ ⟨140,-16⟩ ⟨2,-8⟩ 4))))
private theorem c_91 : checkTwoVarTree true (212992) (860160) (16384) (8192) (-360448) (819200) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY3 (.leaf ⟨0,12⟩ ⟨85,-12⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨-2,-5⟩ 4)) (.leaf ⟨0,12⟩ ⟨81,-8⟩ ⟨0,0⟩ 5)))
private theorem c_92 : checkTwoVarTree true (212992) (876544) (16384) (8192) (-360448) (819200) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-360448) (819200) (32768) (32768) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.leaf ⟨3,24⟩ ⟨130,-14⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨110,-4⟩ ⟨-2,-5⟩ 5)) (.leaf ⟨-1,6⟩ ⟨112,16⟩ ⟨1,-6⟩ 4)) (.splitX2 (.leaf ⟨2,23⟩ ⟨122,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨3,23⟩ ⟨134,-10⟩ ⟨0,0⟩ 3))))
private theorem c_94 : checkTwoVarTree true (245760) (860160) (16384) (8192) (-360448) (819200) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY3 (.leaf ⟨1,12⟩ ⟨100,-10⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨-2,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨134,-16⟩ ⟨-2,-5⟩ 3)) (.leaf ⟨1,12⟩ ⟨94,-8⟩ ⟨0,0⟩ 4)))
private theorem c_95 : checkTwoVarTree true (245760) (876544) (16384) (8192) (-360448) (819200) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-360448) (819200) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX2 t_93 t_96
private theorem c_97 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-360448) (819200) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_93 c_96
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨16,0⟩ ⟨-3,-132⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,23⟩ ⟨116,-24⟩ ⟨0,0⟩ 5) (.leaf ⟨1,24⟩ ⟨168,-16⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,6⟩ ⟨100,-20⟩ ⟨0,0⟩ 2) (.leaf ⟨0,6⟩ ⟨53,-8⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨3,24⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨1,12⟩ ⟨110,-8⟩ ⟨0,0⟩ 4)))
private theorem c_98 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-294912) (819200) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-327680) (819200) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨168,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨70,0⟩ ⟨1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨-1,-3⟩ 2)) (.leaf ⟨0,3⟩ ⟨34,-4⟩ ⟨0,0⟩ 3))) (.leaf ⟨-5,11⟩ ⟨144,44⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,12⟩ ⟨194,-40⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨124,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-5,11⟩ ⟨162,48⟩ ⟨0,0⟩ 3)))
private theorem c_100 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-360448) (819200) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX2 (.leaf ⟨-5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,5⟩ ⟨184,-48⟩ ⟨0,0⟩ 6))
private theorem c_101 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-294912) (819200) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-327680) (819200) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY2 t_99 t_102
private theorem c_103 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-327680) (819200) (65536) (32768) t_103 = true := combine_splitY2 (by decide) c_99 c_102
private def t_104 : TwoVarTree := .splitX2 t_90 t_103
private theorem c_104 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-327680) (819200) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_90 c_103
private def t_105 : TwoVarTree := .splitY2 t_73 t_104
private theorem c_105 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-327680) (819200) (65536) (32768) t_105 = true := combine_splitY2 (by decide) c_73 c_104
private def t_106 : TwoVarTree := .skip
private theorem c_106 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-360448) (884736) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .skip
private theorem c_107 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-360448) (868352) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,13⟩ ⟨138,-18⟩ ⟨0,-4⟩ 5)) (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨17,-1⟩ ⟨0,0⟩ 4)))) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨-1,12⟩ ⟨124,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,8⟩ ⟨140,-16⟩ ⟨-1,-5⟩ 3))) (.splitX2 (.leaf ⟨-1,12⟩ ⟨140,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨0,6⟩ ⟨65,-8⟩ ⟨0,0⟩ 3))))
private theorem c_108 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-360448) (868352) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨28,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-2,23⟩ ⟨162,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨120,-8⟩ ⟨0,0⟩ 3))))
private theorem c_109 : checkTwoVarTree true (180224) (892928) (16384) (8192) (-360448) (868352) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨32,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,4⟩ ⟨200,0⟩ ⟨-3,-8⟩ 3)) (.splitY2 (.leaf ⟨0,4⟩ ⟨184,-4⟩ ⟨-3,-9⟩ 4) (.leaf ⟨0,4⟩ ⟨208,-8⟩ ⟨-3,-9⟩ 3))) (.splitX2 (.leaf ⟨0,3⟩ ⟨33,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨156,-16⟩ ⟨0,0⟩ 3)))
private theorem c_110 : checkTwoVarTree true (180224) (909312) (16384) (8192) (-360448) (868352) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-360448) (868352) (32768) (16384) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX2 t_108 t_111
private theorem c_112 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-360448) (868352) (32768) (16384) t_112 = true := combine_splitX2 (by decide) c_108 c_111
private def t_113 : TwoVarTree := .splitY2 t_107 t_112
private theorem c_113 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-360448) (868352) (32768) (16384) t_113 = true := combine_splitY2 (by decide) c_107 c_112
private def t_114 : TwoVarTree := .skip
private theorem c_114 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-360448) (901120) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-360448) (884736) (32768) (32768) t_115 = true := combine_splitY3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,23⟩ ⟨136,-16⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨2,23⟩ ⟨150,-16⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-1,23⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,11⟩ ⟨124,-16⟩ ⟨1,-8⟩ 3))))))
private theorem c_116 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-360448) (868352) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,11⟩ ⟨124,0⟩ ⟨2,-6⟩ 6)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨106,16⟩ ⟨-1,-6⟩ 4))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,12⟩ ⟨132,0⟩ ⟨3,-8⟩ 2) .skip) (.leaf ⟨0,12⟩ ⟨132,0⟩ ⟨3,-8⟩ 3)) (.leaf ⟨0,6⟩ ⟨74,0⟩ ⟨1,-4⟩ 8))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨122,28⟩ ⟨-1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨0,6⟩ ⟨79,-8⟩ ⟨0,0⟩ 4)))
private theorem c_117 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-360448) (868352) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,11⟩ ⟨122,-16⟩ ⟨1,-6⟩ 4) (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨-1,-3⟩ 3)) (.leaf ⟨1,11⟩ ⟨148,-16⟩ ⟨1,-6⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨130,2⟩ ⟨-2,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨130,56⟩ ⟨1,-7⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨-1,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨72,-12⟩ ⟨-1,-3⟩ 2)) (.leaf ⟨0,0⟩ ⟨176,64⟩ ⟨1,-8⟩ 4)))
private theorem c_118 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-360448) (868352) (32768) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-360448) (868352) (32768) (16384) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY2 t_116 t_119
private theorem c_120 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-360448) (868352) (32768) (16384) t_120 = true := combine_splitY2 (by decide) c_116 c_119
private def t_121 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨65,-2⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨66,2⟩ ⟨-1,-4⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨124,-16⟩ ⟨-3,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨128,48⟩ ⟨1,-8⟩ 3)))))))
private theorem c_121 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-360448) (901120) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY3 t_120 t_121
private theorem c_122 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-360448) (884736) (32768) (32768) t_122 = true := combine_splitY3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitX2 t_115 t_122
private theorem c_123 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-360448) (884736) (32768) (32768) t_123 = true := combine_splitX2 (by decide) c_115 c_122
private def t_124 : TwoVarTree := .splitY2 t_106 t_123
private theorem c_124 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-360448) (884736) (32768) (32768) t_124 = true := combine_splitY2 (by decide) c_106 c_123
private def t_125 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,23⟩ ⟨132,0⟩ ⟨0,0⟩ 3) .skip))))))) .skip))
private theorem c_125 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-294912) (884736) (32768) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨-1,24⟩ ⟨170,-16⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨0,23⟩ ⟨152,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,6⟩ ⟨49,-4⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,11⟩ ⟨94,0⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨-1,23⟩ ⟨164,-16⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨1,11⟩ ⟨82,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,11⟩ ⟨88,0⟩ ⟨0,0⟩ 4)))))
private theorem c_126 : checkTwoVarTree true (163840) (868352) (32768) (16384) (-294912) (868352) (32768) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,12⟩ ⟨108,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨10,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,3⟩ ⟨34,-4⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨0,3⟩ ⟨43,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨0,4⟩ ⟨85,-21⟩ ⟨0,0⟩ 3)))
private theorem c_127 : checkTwoVarTree true (147456) (901120) (16384) (16384) (-294912) (868352) (32768) (16384) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,3⟩ ⟨28,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨142,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-5,11⟩ ⟨130,32⟩ ⟨0,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨16,-1⟩ ⟨0,0⟩ 6))
private theorem c_128 : checkTwoVarTree true (180224) (901120) (16384) (16384) (-294912) (868352) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (163840) (901120) (32768) (16384) (-294912) (868352) (32768) (16384) t_129 = true := combine_splitX2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitY2 t_126 t_129
private theorem c_130 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-294912) (868352) (32768) (16384) t_130 = true := combine_splitY2 (by decide) c_126 c_129
private def t_131 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨36,-4⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨144,-32⟩ ⟨0,0⟩ 3)))))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,12⟩ ⟨148,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨0,6⟩ ⟨79,-8⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 (.leaf ⟨0,3⟩ ⟨40,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨-5,11⟩ ⟨148,36⟩ ⟨0,0⟩ 3))))))
private theorem c_131 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-294912) (901120) (32768) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitY3 t_130 t_131
private theorem c_132 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-294912) (884736) (32768) (32768) t_132 = true := combine_splitY3 (by decide) c_130 c_131
private def t_133 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,23⟩ ⟨134,-8⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨1,23⟩ ⟨140,-10⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨0,23⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,24⟩ ⟨156,-18⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨0,11⟩ ⟨88,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨98,-12⟩ ⟨0,0⟩ 3))))
private theorem c_133 : checkTwoVarTree true (212992) (868352) (16384) (16384) (-294912) (868352) (32768) (16384) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY2 .skip (.leaf ⟨-1,23⟩ ⟨134,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨2,23⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨3,23⟩ ⟨152,-16⟩ ⟨0,0⟩ 6))) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨2,23⟩ ⟨142,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨104,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,15⟩ ⟨172,-4⟩ ⟨1,-6⟩ 4)) (.leaf ⟨1,12⟩ ⟨104,-14⟩ ⟨0,0⟩ 7)))
private theorem c_134 : checkTwoVarTree true (245760) (868352) (16384) (16384) (-294912) (868352) (32768) (16384) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitX2 t_133 t_134
private theorem c_135 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-294912) (868352) (32768) (16384) t_135 = true := combine_splitX2 (by decide) c_133 c_134
private def t_136 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,6⟩ ⟨61,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨0,3⟩ ⟨31,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,3⟩ ⟨42,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨74,-7⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨1,12⟩ ⟨132,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,11⟩ ⟨166,32⟩ ⟨0,0⟩ 3)) (.leaf ⟨-3,9⟩ ⟨208,48⟩ ⟨0,0⟩ 3)))
private theorem c_136 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-294912) (868352) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitY2 t_135 t_136
private theorem c_137 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-294912) (868352) (32768) (16384) t_137 = true := combine_splitY2 (by decide) c_135 c_136
private def t_138 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 (.leaf ⟨0,3⟩ ⟨34,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,3⟩ ⟨39,-5⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,3⟩ ⟨34,-4⟩ ⟨0,0⟩ 5))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,12⟩ ⟨100,-20⟩ ⟨0,0⟩ 5)) (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨200,4⟩ ⟨-3,-9⟩ 5))) (.splitX2 (.leaf ⟨-5,11⟩ ⟨126,32⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨136,72⟩ ⟨1,-5⟩ 4)))))
private theorem c_138 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-311296) (901120) (16384) (16384) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,6⟩ ⟨54,-12⟩ ⟨0,0⟩ 3) .skip)))))
private theorem c_139 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-278528) (901120) (16384) (16384) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,6⟩ ⟨59,-8⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.leaf ⟨0,3⟩ ⟨29,-4⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨0,4⟩ ⟨67,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-6,11⟩ ⟨172,68⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,12⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,12⟩ ⟨132,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,12⟩ ⟨140,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨-5,11⟩ ⟨176,60⟩ ⟨0,0⟩ 4)))
private theorem c_140 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-278528) (901120) (16384) (16384) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitY2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-278528) (901120) (16384) (16384) t_141 = true := combine_splitY2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitX3 t_138 t_141
private theorem c_142 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-294912) (901120) (32768) (16384) t_142 = true := combine_splitX3 (by decide) c_138 c_141
private def t_143 : TwoVarTree := .splitY3 t_137 t_142
private theorem c_143 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-294912) (884736) (32768) (32768) t_143 = true := combine_splitY3 (by decide) c_137 c_142
private def t_144 : TwoVarTree := .splitX2 t_132 t_143
private theorem c_144 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-294912) (884736) (32768) (32768) t_144 = true := combine_splitX2 (by decide) c_132 c_143
private def t_145 : TwoVarTree := .splitY2 t_125 t_144
private theorem c_145 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-294912) (884736) (32768) (32768) t_145 = true := combine_splitY2 (by decide) c_125 c_144
private def t_146 : TwoVarTree := .splitX3 t_124 t_145
private theorem c_146 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-327680) (884736) (65536) (32768) t_146 = true := combine_splitX3 (by decide) c_124 c_145
private def t_147 : TwoVarTree := .splitY3 t_105 t_146
private theorem c_147 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-327680) (851968) (65536) (65536) t_147 = true := combine_splitY3 (by decide) c_105 c_146
private def t_148 : TwoVarTree := .splitX2 t_60 t_147
private theorem c_148 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-327680) (851968) (65536) (65536) t_148 = true := combine_splitX2 (by decide) c_60 c_147

def s3_tree_279 : TwoVarTree := t_148
theorem s3_cert_279 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-327680) (851968) (65536) (65536) s3_tree_279 = true := c_148

end DualSmale
