import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))))
private theorem c_0 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-983040) (-294912) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-1015808) (-311296) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-1032192) (-311296) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨122,-16⟩ ⟨1,0⟩ 3) (.leaf ⟨1,2⟩ ⟨122,-18⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨148,-16⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨1,1⟩ ⟨148,-18⟩ ⟨1,0⟩ 4))))
private theorem c_3 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-999424) (-319488) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨118,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨1,2⟩ ⟨118,-4⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,2⟩ ⟨156,-16⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨100,0⟩ ⟨1,0⟩ 8)) (.leaf ⟨1,1⟩ ⟨142,-6⟩ ⟨1,0⟩ 4))))
private theorem c_4 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-999424) (-303104) (16384) (8192) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-999424) (-311296) (16384) (16384) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-1015808) (-311296) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨88,0⟩ ⟨1,0⟩ 8)) (.leaf ⟨0,2⟩ ⟨90,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨192,50⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨98,-8⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨124,-16⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨198,56⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨122,-20⟩ ⟨1,0⟩ 5)))))
private theorem c_7 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-1015808) (-311296) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-1015808) (-311296) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-311296) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-1015808) (-278528) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨190,68⟩ ⟨1,1⟩ 3)))))) (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨140,-26⟩ ⟨1,0⟩ 6)) (.leaf ⟨1,2⟩ ⟨158,-8⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨112,0⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨132,-18⟩ ⟨1,0⟩ 3)))) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,0⟩ 5))))
private theorem c_11 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨186,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,2⟩ ⟨192,34⟩ ⟨1,1⟩ 4))) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨180,58⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,2⟩ ⟨190,44⟩ ⟨1,1⟩ 5)))))
private theorem c_12 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-1015808) (-278528) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨114,-8⟩ ⟨1,0⟩ 7))) (.leaf ⟨0,2⟩ ⟨122,-4⟩ ⟨1,0⟩ 5)) (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨116,-16⟩ ⟨1,0⟩ 5) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,2⟩ ⟨124,-24⟩ ⟨1,0⟩ 3)))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨1,0⟩ 6))))
private theorem c_13 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-1015808) (-278528) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_11 t_14
private theorem c_15 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-1015808) (-278528) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitY2 t_10 t_15
private theorem c_16 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-278528) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitY3 t_9 t_16
private theorem c_17 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-294912) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_9 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨176,-46⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.leaf ⟨160,28⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨32,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨128,0⟩ ⟨1,-12⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨1,-12⟩ ⟨0,0⟩ 5))))) (.leaf ⟨162,30⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)))
private theorem c_18 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-950272) (-294912) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.leaf ⟨144,60⟩ ⟨0,-4⟩ ⟨-1,0⟩ 7) (.splitY3 (.leaf ⟨146,22⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨144,0⟩ ⟨0,-8⟩ ⟨-1,0⟩ 4)))
private theorem c_19 : checkTwoVarTree false (16384) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨144,44⟩ ⟨0,-2⟩ ⟨-1,0⟩ 3) (.leaf ⟨176,-28⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.leaf ⟨144,-10⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.leaf ⟨148,34⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨168,0⟩ ⟨1,0⟩ 3))))
private theorem c_20 : checkTwoVarTree false (49152) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-950272) (-294912) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨136,46⟩ ⟨0,-4⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨154,12⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,2⟩ ⟨154,14⟩ ⟨1,0⟩ 5)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨136,52⟩ ⟨0,-6⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨170,-4⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,2⟩ ⟨172,-2⟩ ⟨1,0⟩ 5)))
private theorem c_22 : checkTwoVarTree false (32768) (1032192) (32768) (16384) (-950272) (-294912) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-950272) (-294912) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨144,36⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨32,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 5)) (.leaf ⟨144,-12⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨186,48⟩ ⟨1,1⟩ 3) (.leaf ⟨144,40⟩ ⟨0,-8⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨186,54⟩ ⟨1,1⟩ 4)) (.leaf ⟨1,5⟩ ⟨132,-20⟩ ⟨1,0⟩ 4)) (.leaf ⟨146,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5)))
private theorem c_24 : checkTwoVarTree false (81920) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,2⟩ ⟨178,28⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,2⟩ ⟨182,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨194,0⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,1⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,64⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨202,64⟩ ⟨1,1⟩ 3)))
private theorem c_25 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-950272) (-311296) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨182,54⟩ ⟨1,1⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,2⟩ ⟨198,56⟩ ⟨1,1⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_26 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-950272) (-278528) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-950272) (-294912) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨190,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨180,56⟩ ⟨1,1⟩ 5)) (.leaf ⟨-1,1⟩ ⟨218,90⟩ ⟨0,1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨1,0⟩ 5) (.leaf ⟨0,2⟩ ⟨92,-12⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,2⟩ ⟨138,-2⟩ ⟨1,0⟩ 4)))
private theorem c_28 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-950272) (-294912) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (114688) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX2 t_24 t_29
private theorem c_30 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-950272) (-294912) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_24 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨114,-20⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨116,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨1,5⟩ ⟨210,-72⟩ ⟨1,0⟩ 7)) (.splitY2 (.leaf ⟨-1,1⟩ ⟨218,90⟩ ⟨0,1⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨152,-30⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨188,-32⟩ ⟨1,0⟩ 3))))
private theorem c_31 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-950272) (-294912) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-950272) (-294912) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX2 t_23 t_32
private theorem c_33 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-950272) (-294912) (32768) (32768) t_33 = true := combine_splitX2 (by decide) c_23 c_32
private def t_34 : TwoVarTree := .splitY2 t_18 t_33
private theorem c_34 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-294912) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_18 c_33
private def t_35 : TwoVarTree := .splitX3 t_17 t_34
private theorem c_35 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-294912) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_17 c_34
private def t_36 : TwoVarTree := .skip
private theorem c_36 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-1015808) (-311296) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-1032192) (-311296) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,-24⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-8⟩ 5)))) (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,1⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨174,32⟩ ⟨1,1⟩ 4))))))
private theorem c_38 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-999424) (-311296) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨1,1⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨82,-16⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,16⟩ 7) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 5))))) (.leaf ⟨0,0⟩ ⟨186,48⟩ ⟨1,1⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 6) .skip) (.leaf ⟨0,0⟩ ⟨102,-18⟩ ⟨1,0⟩ 3)))
private theorem c_39 : checkTwoVarTree false (147456) (1032192) (16384) (16384) (-999424) (-311296) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨180,48⟩ ⟨1,1⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨92,-10⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨202,64⟩ ⟨1,1⟩ 2) .skip)))
private theorem c_40 : checkTwoVarTree false (180224) (1032192) (16384) (16384) (-999424) (-311296) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-999424) (-311296) (16384) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY2 t_38 t_41
private theorem c_42 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-999424) (-311296) (16384) (16384) t_42 = true := combine_splitY2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitX3 t_37 t_42
private theorem c_43 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-1015808) (-311296) (32768) (16384) t_43 = true := combine_splitX3 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-1032192) (-311296) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-32⟩ 5)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨124,-28⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨108,-28⟩ 4))) (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨162,32⟩ ⟨1,1⟩ 4)))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨112,12⟩ 4) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-6⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-10⟩ 5)))))
private theorem c_45 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-999424) (-311296) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨192,48⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨200,48⟩ ⟨1,1⟩ 3)) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨170,48⟩ ⟨1,1⟩ 5) .skip))
private theorem c_46 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-999424) (-311296) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-999424) (-311296) (16384) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX3 t_44 t_47
private theorem c_48 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-1015808) (-311296) (32768) (16384) t_48 = true := combine_splitX3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitX2 t_43 t_48
private theorem c_49 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-1015808) (-311296) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitY2 t_36 t_49
private theorem c_50 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-1015808) (-311296) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_36 c_49
private def t_51 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-44⟩ 8)))))))))
private theorem c_51 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-1015808) (-278528) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨178,42⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 4))) (.splitY2 (.splitY3 .skip (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨128,10⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 4)))))
private theorem c_52 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-1015808) (-278528) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 4))) (.splitX3 (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨1,0⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨88,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨1,0⟩ 3)))) (.leaf ⟨0,0⟩ ⟨116,-16⟩ ⟨1,0⟩ 5))
private theorem c_53 : checkTwoVarTree false (147456) (1032192) (16384) (16384) (-1015808) (-278528) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨190,56⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨1,0⟩ 5))
private theorem c_54 : checkTwoVarTree false (180224) (1032192) (16384) (16384) (-1015808) (-278528) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-1015808) (-278528) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_52 t_55
private theorem c_56 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-1032192) (-278528) (16384) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-2⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨190,12⟩ ⟨1,1⟩ 6) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-26⟩ 5)))) (.splitX3 .skip (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,1⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨98,-46⟩ 7)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨128,12⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨184,40⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨188,32⟩ ⟨1,1⟩ 4)))
private theorem c_58 : checkTwoVarTree false (212992) (999424) (16384) (16384) (-999424) (-278528) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-8⟩ 5) (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-24⟩ 5) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-12⟩ 5)))) (.splitX3 (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-26⟩ 5)) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨122,28⟩ 5) (.leaf ⟨0,0⟩ ⟨162,32⟩ ⟨1,1⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨178,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨180,32⟩ ⟨1,1⟩ 4)))
private theorem c_59 : checkTwoVarTree false (245760) (999424) (16384) (16384) (-999424) (-278528) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-999424) (-278528) (16384) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_57 t_60
private theorem c_61 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-1015808) (-278528) (32768) (16384) t_61 = true := combine_splitX3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,64⟩ ⟨1,1⟩ 6) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨196,56⟩ ⟨1,1⟩ 4) .skip))
private theorem c_62 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-1015808) (-278528) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-1015808) (-278528) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_56 t_63
private theorem c_64 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-1015808) (-278528) (32768) (16384) t_64 = true := combine_splitX2 (by decide) c_56 c_63
private def t_65 : TwoVarTree := .splitY2 t_51 t_64
private theorem c_65 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-1015808) (-278528) (32768) (16384) t_65 = true := combine_splitY2 (by decide) c_51 c_64
private def t_66 : TwoVarTree := .splitY3 t_50 t_65
private theorem c_66 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-1015808) (-294912) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_50 c_65
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-16⟩ 4))))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,8⟩ 6) (.splitY2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,0⟩ 6)))))))
private theorem c_67 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-966656) (-311296) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨9,-45⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨3,-24⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨7,-43⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨3,-25⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨2,-13⟩ ⟨0,0⟩ 2)) (.leaf ⟨32,0⟩ ⟨2,-11⟩ ⟨0,0⟩ 3))))
private theorem c_68 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-933888) (-311296) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-311296) (32768) (16384) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_70 : checkTwoVarTree false (163840) (933888) (32768) (16384) (-950272) (-278528) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨3,-25⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,4⟩ ⟨172,16⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,2⟩ ⟨178,16⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨186,0⟩ ⟨1,1⟩ 4))) (.leaf ⟨128,0⟩ ⟨3,-25⟩ ⟨0,0⟩ 2)))
private theorem c_71 : checkTwoVarTree false (147456) (966656) (16384) (16384) (-950272) (-278528) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨7,-43⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_72 : checkTwoVarTree false (180224) (958464) (16384) (8192) (-950272) (-278528) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨168,-2⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨168,14⟩ ⟨1,1⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨168,32⟩ ⟨1,1⟩ 4))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨116,12⟩ 4)) (.leaf ⟨0,0⟩ ⟨176,14⟩ ⟨1,1⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨170,24⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨176,32⟩ ⟨1,1⟩ 4))))
private theorem c_73 : checkTwoVarTree false (180224) (974848) (16384) (8192) (-966656) (-278528) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.leaf ⟨32,0⟩ ⟨2,-11⟩ ⟨0,0⟩ 2)
private theorem c_74 : checkTwoVarTree false (180224) (974848) (16384) (8192) (-933888) (-278528) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree false (180224) (974848) (16384) (8192) (-950272) (-278528) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY2 t_72 t_75
private theorem c_76 : checkTwoVarTree false (180224) (966656) (16384) (16384) (-950272) (-278528) (32768) (16384) t_76 = true := combine_splitY2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitX2 t_71 t_76
private theorem c_77 : checkTwoVarTree false (163840) (966656) (32768) (16384) (-950272) (-278528) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY2 t_70 t_77
private theorem c_78 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-278528) (32768) (16384) t_78 = true := combine_splitY2 (by decide) c_70 c_77
private def t_79 : TwoVarTree := .splitY3 t_69 t_78
private theorem c_79 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-294912) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_69 c_78
private def t_80 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-30⟩ 7)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-8⟩ 6) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-24⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,8⟩ 3)))))
private theorem c_80 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-966656) (-319488) (16384) (8192) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,6⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,0⟩ 5))) (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-16⟩ 4) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-16⟩ 4)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨116,0⟩ 4))))
private theorem c_81 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-966656) (-303104) (16384) (8192) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-966656) (-311296) (16384) (16384) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨132,12⟩ 6)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,8⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-1,0⟩ ⟨128,28⟩ 4))) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,6⟩ 3) (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨124,14⟩ 3)) (.leaf ⟨128,0⟩ ⟨27,-113⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨128,0⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨128,10⟩ 6))))
private theorem c_83 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-933888) (-319488) (16384) (8192) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨12,-47⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,0⟩ ⟨120,34⟩ 4) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨110,-12⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨13,-55⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨31,-107⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 2))))
private theorem c_84 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-933888) (-303104) (16384) (8192) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-933888) (-311296) (16384) (16384) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX3 t_82 t_85
private theorem c_86 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-950272) (-311296) (32768) (16384) t_86 = true := combine_splitX3 (by decide) c_82 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,-2⟩ 3)))))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_87 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-950272) (-278528) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨116,8⟩ 4)) (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨112,6⟩ 6))) (.leaf ⟨128,0⟩ ⟨27,-111⟩ ⟨0,0⟩ 3))
private theorem c_88 : checkTwoVarTree false (212992) (958464) (16384) (8192) (-950272) (-278528) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨102,-12⟩ 5) (.splitX2 .skip (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨100,-4⟩ 8))) (.leaf ⟨8,31⟩ ⟨32,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-40⟩ 7) (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨116,32⟩ 3)) (.leaf ⟨8,31⟩ ⟨32,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3))
private theorem c_89 : checkTwoVarTree false (212992) (974848) (16384) (8192) (-950272) (-278528) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (212992) (966656) (16384) (16384) (-950272) (-278528) (32768) (16384) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨114,8⟩ 4)) (.splitX3 (.splitY3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨118,38⟩ 3)) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨114,30⟩ 7))) (.leaf ⟨32,0⟩ ⟨8,-27⟩ ⟨0,0⟩ 3))
private theorem c_91 : checkTwoVarTree false (245760) (958464) (16384) (8192) (-950272) (-278528) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,10⟩ 7) (.splitX2 (.leaf ⟨0,0⟩ ⟨178,-4⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,1⟩ 7))) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,14⟩ 4)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨114,30⟩ 5) (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,26⟩ 5))) (.leaf ⟨128,0⟩ ⟨35,-123⟩ ⟨0,0⟩ 2))
private theorem c_92 : checkTwoVarTree false (245760) (974848) (16384) (8192) (-950272) (-278528) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree false (245760) (966656) (16384) (16384) (-950272) (-278528) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitX2 t_90 t_93
private theorem c_94 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-950272) (-278528) (32768) (16384) t_94 = true := combine_splitX2 (by decide) c_90 c_93
private def t_95 : TwoVarTree := .splitY2 t_87 t_94
private theorem c_95 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-950272) (-278528) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_87 c_94
private def t_96 : TwoVarTree := .splitY3 t_86 t_95
private theorem c_96 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-950272) (-294912) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_86 c_95
private def t_97 : TwoVarTree := .splitX2 t_79 t_96
private theorem c_97 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-950272) (-294912) (32768) (32768) t_97 = true := combine_splitX2 (by decide) c_79 c_96
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨156,32⟩ ⟨1,1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨1,1⟩ 7) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,1⟩ 4))) (.leaf ⟨0,0⟩ ⟨196,48⟩ ⟨1,1⟩ 6)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨180,40⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨128,0⟩ ⟨3,-24⟩ ⟨0,0⟩ 2)))
private theorem c_98 : checkTwoVarTree false (147456) (991232) (16384) (8192) (-950272) (-294912) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨170,48⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨190,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,2⟩ ⟨100,-16⟩ ⟨1,0⟩ 8))
private theorem c_99 : checkTwoVarTree false (147456) (1007616) (16384) (8192) (-950272) (-311296) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨100,-16⟩ ⟨1,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨1,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨102,-18⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨116,-40⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨136,-16⟩ ⟨1,0⟩ 3))
private theorem c_100 : checkTwoVarTree false (147456) (1007616) (16384) (8192) (-950272) (-278528) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree false (147456) (1007616) (16384) (8192) (-950272) (-294912) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY2 t_98 t_101
private theorem c_102 : checkTwoVarTree false (147456) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨156,16⟩ ⟨1,1⟩ 8) (.leaf ⟨0,0⟩ ⟨186,0⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨158,32⟩ ⟨1,1⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨166,28⟩ ⟨1,1⟩ 5)) (.leaf ⟨0,0⟩ ⟨166,32⟩ ⟨1,1⟩ 6))) (.leaf ⟨0,0⟩ ⟨192,48⟩ ⟨1,1⟩ 8))
private theorem c_103 : checkTwoVarTree false (180224) (991232) (16384) (8192) (-950272) (-311296) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨182,48⟩ ⟨1,1⟩ 3))) (.leaf ⟨43,96⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_104 : checkTwoVarTree false (180224) (991232) (16384) (8192) (-950272) (-278528) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree false (180224) (991232) (16384) (8192) (-950272) (-294912) (32768) (32768) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨190,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨172,48⟩ ⟨1,1⟩ 5)) (.leaf ⟨28,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨192,64⟩ ⟨1,1⟩ 5) (.leaf ⟨-1,3⟩ ⟨102,0⟩ ⟨1,0⟩ 5)))
private theorem c_106 : checkTwoVarTree false (180224) (1007616) (16384) (8192) (-950272) (-294912) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree false (180224) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX2 t_102 t_107
private theorem c_108 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-950272) (-294912) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_102 c_107
private def t_109 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨76,-10⟩ ⟨1,0⟩ 5) (.splitX3 (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨1,0⟩ 4) (.leaf ⟨3,12⟩ ⟨180,-60⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨74,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨5,15⟩ ⟨188,-64⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨122,-48⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨120,-16⟩ ⟨1,0⟩ 7))
private theorem c_109 : checkTwoVarTree false (147456) (1024000) (16384) (8192) (-950272) (-294912) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.leaf ⟨0,0⟩ ⟨140,-22⟩ ⟨1,0⟩ 7)
private theorem c_110 : checkTwoVarTree false (147456) (1040384) (16384) (8192) (-950272) (-294912) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY2 t_109 t_110
private theorem c_111 : checkTwoVarTree false (147456) (1032192) (16384) (16384) (-950272) (-294912) (32768) (32768) t_111 = true := combine_splitY2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,64⟩ ⟨1,1⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,7⟩ ⟨132,-20⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨17,41⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 4)))
private theorem c_112 : checkTwoVarTree false (180224) (1032192) (16384) (16384) (-950272) (-294912) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-950272) (-294912) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitY2 t_108 t_113
private theorem c_114 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-950272) (-294912) (32768) (32768) t_114 = true := combine_splitY2 (by decide) c_108 c_113
private def t_115 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-6⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨104,-20⟩ 3)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,-48⟩ 3) (.leaf ⟨-1,0⟩ ⟨0,0⟩ ⟨96,4⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,32⟩ ⟨1,1⟩ 6) (.leaf ⟨-1,-1⟩ ⟨-2,0⟩ ⟨118,22⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,1⟩ 5))) (.leaf ⟨25,97⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_115 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-950272) (-311296) (32768) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨190,40⟩ ⟨1,1⟩ 6) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨27,102⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_116 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-950272) (-278528) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY3 t_115 t_116
private theorem c_117 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-950272) (-294912) (32768) (32768) t_117 = true := combine_splitY3 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨196,40⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨17,69⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨206,70⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 7)))
private theorem c_118 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-950272) (-294912) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree false (212992) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨1,1⟩ 8) (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,1⟩ 4)) (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨188,-2⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,16⟩ ⟨1,1⟩ 4))) (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 2))
private theorem c_120 : checkTwoVarTree false (245760) (991232) (16384) (8192) (-950272) (-311296) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨7,16⟩ ⟨32,0⟩ ⟨0,0⟩ 3))
private theorem c_121 : checkTwoVarTree false (245760) (991232) (16384) (8192) (-950272) (-278528) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY3 t_120 t_121
private theorem c_122 : checkTwoVarTree false (245760) (991232) (16384) (8192) (-950272) (-294912) (32768) (32768) t_122 = true := combine_splitY3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨186,32⟩ ⟨1,1⟩ 4)) (.leaf ⟨28,67⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨190,64⟩ ⟨1,1⟩ 7))
private theorem c_123 : checkTwoVarTree false (245760) (1007616) (16384) (8192) (-950272) (-294912) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitY2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (245760) (999424) (16384) (16384) (-950272) (-294912) (32768) (32768) t_124 = true := combine_splitY2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitX2 t_119 t_124
private theorem c_125 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-950272) (-294912) (32768) (32768) t_125 = true := combine_splitX2 (by decide) c_119 c_124
private def t_126 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨204,72⟩ ⟨1,1⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨-1,4⟩ ⟨172,-76⟩ ⟨1,0⟩ 4)) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,70⟩ ⟨1,1⟩ 8) .skip))
private theorem c_126 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-950272) (-294912) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-950272) (-294912) (32768) (32768) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitX2 t_114 t_127
private theorem c_128 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-950272) (-294912) (32768) (32768) t_128 = true := combine_splitX2 (by decide) c_114 c_127
private def t_129 : TwoVarTree := .splitY2 t_97 t_128
private theorem c_129 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-950272) (-294912) (32768) (32768) t_129 = true := combine_splitY2 (by decide) c_97 c_128
private def t_130 : TwoVarTree := .splitX3 t_66 t_129
private theorem c_130 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-983040) (-294912) (65536) (32768) t_130 = true := combine_splitX3 (by decide) c_66 c_129
private def t_131 : TwoVarTree := .splitX2 t_35 t_130
private theorem c_131 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-983040) (-294912) (65536) (32768) t_131 = true := combine_splitX2 (by decide) c_35 c_130
private def t_132 : TwoVarTree := .splitY2 t_0 t_131
private theorem c_132 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-294912) (65536) (32768) t_132 = true := combine_splitY2 (by decide) c_0 c_131

def s2_tree_89 : TwoVarTree := t_132
theorem s2_cert_89 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-294912) (65536) (32768) s2_tree_89 = true := c_132

end DualSmale
