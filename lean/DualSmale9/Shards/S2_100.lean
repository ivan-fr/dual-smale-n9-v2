import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨144,20⟩ ⟨-2,-2⟩ ⟨-1,0⟩ 2) (.leaf ⟨152,30⟩ ⟨-3,-2⟩ ⟨-1,0⟩ 3)))) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 7)))
private theorem c_0 : checkTwoVarTree false (65536) (851968) (65536) (65536) (-983040) (-65536) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨152,18⟩ ⟨-4,-4⟩ ⟨-1,0⟩ 3)) (.leaf ⟨160,-2⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))))
private theorem c_1 : checkTwoVarTree false (196608) (851968) (65536) (65536) (-983040) (-98304) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨128,24⟩ ⟨-4,-3⟩ ⟨-1,0⟩ 3) (.leaf ⟨130,10⟩ ⟨-4,-4⟩ ⟨-1,0⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨142,2⟩ ⟨-4,-2⟩ ⟨-1,0⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨144,20⟩ ⟨-5,-5⟩ ⟨-1,0⟩ 3) (.leaf ⟨138,46⟩ ⟨-5,-9⟩ ⟨-1,0⟩ 3)) (.splitY2 (.leaf ⟨144,18⟩ ⟨-6,-6⟩ ⟨-1,0⟩ 4) (.leaf ⟨144,48⟩ ⟨-5,-7⟩ ⟨-1,0⟩ 3)))))))
private theorem c_2 : checkTwoVarTree false (196608) (851968) (65536) (65536) (-983040) (-32768) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (196608) (851968) (65536) (65536) (-983040) (-65536) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-983040) (-65536) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.splitX3 .skip (.leaf ⟨128,-36⟩ ⟨0,0⟩ ⟨0,1⟩ 2))))))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨134,-18⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨120,-22⟩ ⟨1,0⟩ 6) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,-18⟩ ⟨1,0⟩ 3))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,-46⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨128,-36⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨122,-6⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨128,-10⟩ ⟨1,0⟩ 5))))))))
private theorem c_5 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-1015808) (-98304) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨1,0⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨136,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨168,16⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨168,16⟩ ⟨1,0⟩ 4))))
private theorem c_6 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-114688) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,-32⟩ ⟨1,-1⟩ 5))))) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨150,-54⟩ ⟨1,-1⟩ 8) (.leaf ⟨1,3⟩ ⟨140,0⟩ ⟨1,-1⟩ 6)) (.splitY2 (.leaf ⟨1,0⟩ ⟨144,18⟩ ⟨1,0⟩ 6) (.leaf ⟨1,2⟩ ⟨132,-18⟩ ⟨1,-1⟩ 5))))
private theorem c_7 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-81920) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,-36⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨168,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,3⟩ ⟨162,-8⟩ ⟨1,-1⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨156,-32⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨194,-8⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,1⟩ ⟨176,-16⟩ ⟨1,-1⟩ 5))
private theorem c_9 : checkTwoVarTree false (16384) (1032192) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨160,16⟩ ⟨1,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨124,-18⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨116,-18⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,1⟩ ⟨196,-16⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨1,2⟩ ⟨136,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨156,-8⟩ ⟨1,-1⟩ 5)))
private theorem c_10 : checkTwoVarTree false (49152) (1032192) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (32768) (1032192) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY2 t_8 t_11
private theorem c_12 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨140,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨156,-8⟩ ⟨1,0⟩ 5))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨136,-20⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨186,-16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,0⟩ ⟨1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,3⟩ ⟨210,-46⟩ ⟨1,0⟩ 4))))
private theorem c_13 : checkTwoVarTree false (81920) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨132,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,0⟩ 4))) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨144,4⟩ ⟨1,0⟩ 5)))
private theorem c_14 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨130,-10⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨158,8⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨130,0⟩ ⟨1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨130,4⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨186,-4⟩ ⟨1,0⟩ 3)))
private theorem c_15 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (114688) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_13 t_16
private theorem c_17 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨186,-18⟩ ⟨1,0⟩ 6) (.leaf ⟨1,1⟩ ⟨218,-46⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨150,8⟩ ⟨1,0⟩ 5) (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨176,32⟩ ⟨1,0⟩ 4)))
private theorem c_18 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX2 t_12 t_19
private theorem c_20 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-1015808) (-98304) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitY2 t_5 t_20
private theorem c_21 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-98304) (32768) (32768) t_21 = true := combine_splitY2 (by decide) c_5 c_20
private def t_22 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨138,34⟩ ⟨-3,-4⟩ ⟨-1,0⟩ 2) (.leaf ⟨138,28⟩ ⟨-4,-4⟩ ⟨-1,0⟩ 7)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨126,0⟩ ⟨-4,-7⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitY3 (.leaf ⟨0,1⟩ ⟨148,8⟩ ⟨1,0⟩ 6) (.leaf ⟨0,1⟩ ⟨160,16⟩ ⟨1,0⟩ 4))))))
private theorem c_22 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-950272) (-98304) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨116,20⟩ ⟨-2,-6⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨1,-1⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))
private theorem c_23 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-950272) (-98304) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨0,4⟩ ⟨208,28⟩ ⟨1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 6)))
private theorem c_24 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-950272) (-98304) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-950272) (-98304) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-98304) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-98304) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨124,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨126,-32⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨124,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨120,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨116,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨120,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))))))
private theorem c_28 : checkTwoVarTree false (32768) (950272) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨126,-32⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨130,2⟩ ⟨1,0⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨136,-2⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,16⟩ ⟨1,0⟩ 4)))))))
private theorem c_29 : checkTwoVarTree false (98304) (950272) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨66,0⟩ ⟨1,-1⟩ 5)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨128,-24⟩ ⟨1,-1⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨130,-16⟩ ⟨1,-1⟩ 5))))) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨154,-34⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,2⟩ ⟨66,1⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,-32⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨114,-16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,2⟩ ⟨146,-6⟩ ⟨1,-1⟩ 4))))
private theorem c_31 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-49152) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨140,-26⟩ ⟨1,-2⟩ 6))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,-16⟩ ⟨1,-2⟩ 6)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨136,-12⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨168,-24⟩ ⟨1,-1⟩ 4)))))
private theorem c_32 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1032192) (-16384) (16384) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨66,1⟩ ⟨1,-1⟩ 5) (.splitX2 (.leaf ⟨1,1⟩ ⟨186,-8⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,3⟩ ⟨122,-4⟩ ⟨1,-2⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨150,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨134,-16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨180,0⟩ ⟨1,-1⟩ 4)))
private theorem c_33 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-999424) (-16384) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-16384) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_31 t_34
private theorem c_35 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨66,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨204,-8⟩ ⟨1,-2⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨166,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨154,2⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨170,-8⟩ ⟨1,-1⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨200,-24⟩ ⟨1,-2⟩ 4) (.leaf ⟨0,1⟩ ⟨130,8⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨204,0⟩ ⟨1,-2⟩ 6)))
private theorem c_36 : checkTwoVarTree false (16384) (1032192) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨138,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨188,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨172,-18⟩ ⟨1,-1⟩ 8)) (.leaf ⟨1,1⟩ ⟨206,-8⟩ ⟨1,-1⟩ 4))
private theorem c_37 : checkTwoVarTree false (49152) (1032192) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (32768) (1032192) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_35 t_38
private theorem c_39 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨112,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨128,-32⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨130,-16⟩ ⟨1,-1⟩ 4))))
private theorem c_40 : checkTwoVarTree false (81920) (991232) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨108,-16⟩ ⟨1,-1⟩ 4)) (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨124,-36⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,1⟩ ⟨208,-50⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨114,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,2⟩ ⟨126,-30⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,1⟩ ⟨210,-52⟩ ⟨1,0⟩ 3)))
private theorem c_41 : checkTwoVarTree false (81920) (1007616) (16384) (8192) (-1015808) (-32768) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (81920) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨150,12⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨164,6⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨132,8⟩ ⟨1,0⟩ 7) (.leaf ⟨1,1⟩ ⟨176,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨144,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨164,-16⟩ ⟨1,-1⟩ 4))))
private theorem c_43 : checkTwoVarTree false (114688) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,2⟩ ⟨152,-44⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨168,-4⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨168,-38⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨128,-4⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,4⟩ ⟨218,-52⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨194,-24⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨156,32⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨182,-20⟩ ⟨1,-1⟩ 5)))
private theorem c_45 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_39 t_46
private theorem c_47 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_39 c_46
private def t_48 : TwoVarTree := .splitY2 t_30 t_47
private theorem c_48 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-32768) (32768) (32768) t_48 = true := combine_splitY2 (by decide) c_30 c_47
private def t_49 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 6))))
private theorem c_49 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-950272) (-32768) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨0,3⟩ ⟨150,12⟩ ⟨1,-2⟩ 7)) (.splitY2 (.leaf ⟨1,1⟩ ⟨208,4⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨202,40⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2)))
private theorem c_50 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-950272) (-32768) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨178,-6⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitY2 (.splitY3 (.leaf ⟨9,20⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨174,0⟩ ⟨1,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2)))
private theorem c_51 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-950272) (-32768) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-950272) (-32768) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_49 t_52
private theorem c_53 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-32768) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitX3 t_48 t_53
private theorem c_54 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-32768) (65536) (32768) t_54 = true := combine_splitX3 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitY3 t_27 t_54
private theorem c_55 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-65536) (65536) (65536) t_55 = true := combine_splitY3 (by decide) c_27 c_54
private def t_56 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨86,8⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,1⟩ ⟨86,6⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,5⟩ ⟨126,-24⟩ ⟨1,0⟩ 4)))) (.splitY2 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨188,54⟩ ⟨1,1⟩ 3) (.leaf ⟨0,1⟩ ⟨96,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,6⟩ ⟨102,8⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 7))))))
private theorem c_56 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-114688) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨112,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨96,8⟩ ⟨1,0⟩ 5))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,1⟩ ⟨82,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,4⟩ ⟨118,-14⟩ ⟨1,0⟩ 4)))) (.splitX2 (.leaf ⟨0,1⟩ ⟨110,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨114,0⟩ ⟨1,0⟩ 5))))))
private theorem c_57 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .skip
private theorem c_59 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1032192) (-114688) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-999424) (-114688) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6))) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨84,-4⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨1,0⟩ 3))))) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 8)))
private theorem c_61 : checkTwoVarTree false (212992) (966656) (16384) (16384) (-999424) (-114688) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-2,4⟩ ⟨184,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨108,-42⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨182,32⟩ ⟨1,1⟩ 4) (.leaf ⟨0,0⟩ ⟨188,48⟩ ⟨1,1⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨90,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨104,-16⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨1,0⟩ 4))))
private theorem c_62 : checkTwoVarTree false (245760) (966656) (16384) (16384) (-999424) (-114688) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-999424) (-114688) (16384) (16384) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_60 t_63
private theorem c_64 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-999424) (-114688) (16384) (16384) t_64 = true := combine_splitY2 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitX3 t_59 t_64
private theorem c_65 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-114688) (32768) (16384) t_65 = true := combine_splitX3 (by decide) c_59 c_64
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1032192) (-81920) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-4,8⟩ ⟨178,48⟩ ⟨1,1⟩ 4)))))
private theorem c_67 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-999424) (-81920) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨88,0⟩ ⟨1,0⟩ 5)) (.splitY2 (.splitY3 .skip (.leaf ⟨0,2⟩ ⟨200,48⟩ ⟨1,1⟩ 3)) (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨1,0⟩ 6))) (.splitX2 (.leaf ⟨0,2⟩ ⟨120,-6⟩ ⟨1,0⟩ 4) (.leaf ⟨1,6⟩ ⟨160,-64⟩ ⟨1,0⟩ 3)))
private theorem c_68 : checkTwoVarTree false (212992) (966656) (16384) (16384) (-999424) (-81920) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨-4,6⟩ ⟨190,64⟩ ⟨1,1⟩ 6) (.splitY2 (.leaf ⟨-2,4⟩ ⟨186,56⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨120,-36⟩ ⟨1,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨1,0⟩ 4) (.leaf ⟨-2,8⟩ ⟨124,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨-1,12⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_69 : checkTwoVarTree false (245760) (966656) (16384) (16384) (-999424) (-81920) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-999424) (-81920) (16384) (16384) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-999424) (-81920) (16384) (16384) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitX3 t_66 t_71
private theorem c_72 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-81920) (32768) (16384) t_72 = true := combine_splitX3 (by decide) c_66 c_71
private def t_73 : TwoVarTree := .splitY3 t_65 t_72
private theorem c_73 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_65 c_72
private def t_74 : TwoVarTree := .splitX2 t_58 t_73
private theorem c_74 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-1015808) (-98304) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_58 c_73
private def t_75 : TwoVarTree := (.splitX2 (.leaf ⟨136,4⟩ ⟨-4,-6⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨146,26⟩ ⟨-5,-4⟩ ⟨-1,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨126,0⟩ ⟨1,0⟩ 8)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨146,0⟩ ⟨1,0⟩ 4)))))
private theorem c_75 : checkTwoVarTree false (163840) (933888) (32768) (16384) (-950272) (-98304) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))
private theorem c_76 : checkTwoVarTree false (147456) (966656) (16384) (16384) (-950272) (-98304) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨1,0⟩ 8) (.leaf ⟨0,0⟩ ⟨172,16⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))
private theorem c_77 : checkTwoVarTree false (180224) (966656) (16384) (16384) (-950272) (-98304) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (163840) (966656) (32768) (16384) (-950272) (-98304) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-98304) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitY2 (.leaf ⟨148,12⟩ ⟨-6,-7⟩ ⟨-1,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨14,-55⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨17,-61⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,0⟩ 4))))
private theorem c_80 : checkTwoVarTree false (212992) (933888) (16384) (16384) (-950272) (-98304) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨160,-2⟩ ⟨-7,-12⟩ ⟨-1,0⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨-1,19⟩ ⟨136,-8⟩ ⟨1,0⟩ 4))) (.splitY3 (.leaf ⟨64,0⟩ ⟨17,-53⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 4)))
private theorem c_81 : checkTwoVarTree false (245760) (933888) (16384) (16384) (-950272) (-98304) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-950272) (-98304) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨64,0⟩ ⟨19,-61⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨152,0⟩ ⟨1,0⟩ 5)))
private theorem c_83 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-950272) (-98304) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-950272) (-98304) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_79 t_84
private theorem c_85 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-950272) (-98304) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_79 c_84
private def t_86 : TwoVarTree := .splitX3 t_74 t_85
private theorem c_86 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-983040) (-98304) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_74 c_85
private def t_87 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨136,-12⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,4⟩ ⟨126,-36⟩ ⟨1,0⟩ 6)) (.splitX2 (.leaf ⟨0,1⟩ ⟨122,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨132,-8⟩ ⟨1,0⟩ 3))))))
private theorem c_87 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-49152) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨138,-2⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨116,0⟩ ⟨1,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨112,8⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,1⟩ ⟨132,4⟩ ⟨1,0⟩ 6)))))
private theorem c_88 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-16384) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,4⟩ ⟨100,0⟩ ⟨1,0⟩ 5))))))
private theorem c_90 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1032192) (-49152) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-4,8⟩ ⟨188,56⟩ ⟨1,1⟩ 3)))))
private theorem c_91 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-999424) (-49152) (16384) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨2,10⟩ ⟨142,-36⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨118,-8⟩ ⟨1,0⟩ 3))) (.splitY2 (.leaf ⟨-4,8⟩ ⟨206,68⟩ ⟨1,1⟩ 4) (.leaf ⟨1,1⟩ ⟨142,-74⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨0,1⟩ ⟨132,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨126,0⟩ ⟨1,0⟩ 3)))
private theorem c_92 : checkTwoVarTree false (212992) (966656) (16384) (16384) (-999424) (-49152) (16384) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨120,0⟩ ⟨1,0⟩ 5))
private theorem c_93 : checkTwoVarTree false (245760) (966656) (16384) (16384) (-999424) (-49152) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-999424) (-49152) (16384) (16384) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_91 t_94
private theorem c_95 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-999424) (-49152) (16384) (16384) t_95 = true := combine_splitY2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitX3 t_90 t_95
private theorem c_96 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-49152) (32768) (16384) t_96 = true := combine_splitX3 (by decide) c_90 c_95
private def t_97 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))))))
private theorem c_97 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1032192) (-16384) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4))))) (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,4⟩ ⟨140,-30⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨142,6⟩ ⟨1,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨150,-84⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,10⟩ ⟨126,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨140,0⟩ ⟨1,0⟩ 4))))
private theorem c_98 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-999424) (-16384) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX3 t_97 t_98
private theorem c_99 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-16384) (32768) (16384) t_99 = true := combine_splitX3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitY3 t_96 t_99
private theorem c_100 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitX2 t_89 t_100
private theorem c_101 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_89 c_100
private def t_102 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 6)))
private theorem c_102 : checkTwoVarTree false (163840) (933888) (32768) (16384) (-950272) (-32768) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨156,16⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,2⟩ ⟨172,42⟩ ⟨1,0⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨0,2⟩ ⟨150,2⟩ ⟨1,0⟩ 6) (.leaf ⟨0,1⟩ ⟨150,16⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨164,32⟩ ⟨1,0⟩ 4)))
private theorem c_103 : checkTwoVarTree false (163840) (966656) (32768) (16384) (-950272) (-32768) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree false (163840) (950272) (32768) (32768) (-950272) (-32768) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨10,-37⟩ ⟨0,0⟩ 3) (.leaf ⟨128,26⟩ ⟨-4,-6⟩ ⟨-1,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨130,0⟩ ⟨1,0⟩ 5)) (.splitX3 (.leaf ⟨128,0⟩ ⟨36,-109⟩ ⟨0,0⟩ 4) (.leaf ⟨0,6⟩ ⟨158,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨64,0⟩ ⟨20,-61⟩ ⟨0,0⟩ 3)))
private theorem c_105 : checkTwoVarTree false (229376) (933888) (32768) (16384) (-950272) (-32768) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 8))
private theorem c_106 : checkTwoVarTree false (229376) (966656) (32768) (16384) (-950272) (-32768) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree false (229376) (950272) (32768) (32768) (-950272) (-32768) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX2 t_104 t_107
private theorem c_108 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-950272) (-32768) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_104 c_107
private def t_109 : TwoVarTree := .splitX3 t_101 t_108
private theorem c_109 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-983040) (-32768) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_101 c_108
private def t_110 : TwoVarTree := .splitY3 t_86 t_109
private theorem c_110 : checkTwoVarTree false (196608) (950272) (65536) (32768) (-983040) (-65536) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_86 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,0⟩ 6)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨132,8⟩ ⟨1,0⟩ 5))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨144,-20⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨106,4⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨142,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨144,-12⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨154,32⟩ ⟨1,0⟩ 4))))
private theorem c_111 : checkTwoVarTree false (147456) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,0⟩ 7)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨120,-18⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,1⟩ ⟨114,-2⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨118,-4⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨154,0⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨138,-16⟩ ⟨1,0⟩ 7) (.leaf ⟨0,2⟩ ⟨164,16⟩ ⟨1,0⟩ 3))))
private theorem c_112 : checkTwoVarTree false (180224) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))
private theorem c_114 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-950272) (-98304) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-983040) (-98304) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨148,16⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨150,32⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨1,0⟩ 7) (.leaf ⟨0,1⟩ ⟨178,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨176,48⟩ ⟨1,0⟩ 3))))
private theorem c_116 : checkTwoVarTree false (147456) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨116,0⟩ ⟨1,0⟩ 7)) (.leaf ⟨0,1⟩ ⟨168,-16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨128,-8⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨158,16⟩ ⟨1,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,0⟩ 4) (.leaf ⟨-2,4⟩ ⟨178,32⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨140,8⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,2⟩ ⟨186,44⟩ ⟨1,0⟩ 3))))
private theorem c_117 : checkTwoVarTree false (180224) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX2 t_116 t_117
private theorem c_118 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_118 = true := combine_splitX2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := (.splitX2 (.leaf ⟨13,43⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-3,4⟩ ⟨216,88⟩ ⟨1,0⟩ 4))
private theorem c_119 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-950272) (-32768) (32768) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-983040) (-32768) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitY3 t_115 t_120
private theorem c_121 : checkTwoVarTree false (163840) (999424) (32768) (16384) (-983040) (-65536) (65536) (65536) t_121 = true := combine_splitY3 (by decide) c_115 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨164,0⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨166,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,1⟩ ⟨182,32⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,1⟩ ⟨158,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨172,32⟩ ⟨1,0⟩ 4)))
private theorem c_122 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 8) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨-2,1⟩ ⟨212,90⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))
private theorem c_123 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-950272) (-98304) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX3 t_122 t_123
private theorem c_124 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-983040) (-98304) (65536) (32768) t_124 = true := combine_splitX3 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨168,32⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨190,56⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨0,1⟩ ⟨154,32⟩ ⟨1,0⟩ 4) (.leaf ⟨-2,4⟩ ⟨202,62⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)))
private theorem c_125 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-983040) (-32768) (65536) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY3 t_124 t_125
private theorem c_126 : checkTwoVarTree false (163840) (1032192) (32768) (16384) (-983040) (-65536) (65536) (65536) t_126 = true := combine_splitY3 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_121 t_126
private theorem c_127 : checkTwoVarTree false (163840) (1015808) (32768) (32768) (-983040) (-65536) (65536) (65536) t_127 = true := combine_splitY2 (by decide) c_121 c_126
private def t_128 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨104,-8⟩ ⟨1,0⟩ 4)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨0,0⟩ ⟨114,0⟩ ⟨1,0⟩ 6)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,4⟩ ⟨100,0⟩ ⟨1,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,0⟩ 4)))
private theorem c_128 : checkTwoVarTree false (212992) (991232) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,22⟩ ⟨180,-12⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨140,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨0,1⟩ ⟨136,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨1,0⟩ 3)))
private theorem c_129 : checkTwoVarTree false (212992) (1007616) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree false (212992) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨84,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨90,-8⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨90,0⟩ ⟨1,0⟩ 5))) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨96,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,2⟩ ⟨100,0⟩ ⟨1,0⟩ 7)) (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨1,0⟩ 4)))
private theorem c_131 : checkTwoVarTree false (245760) (991232) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,-24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨140,-32⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨156,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨132,-4⟩ ⟨1,0⟩ 5))
private theorem c_132 : checkTwoVarTree false (245760) (1007616) (16384) (8192) (-1015808) (-98304) (32768) (32768) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitY2 t_131 t_132
private theorem c_133 : checkTwoVarTree false (245760) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_133 = true := combine_splitY2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX2 t_130 t_133
private theorem c_134 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_134 = true := combine_splitX2 (by decide) c_130 c_133
private def t_135 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨194,32⟩ ⟨1,0⟩ 7) (.leaf ⟨-7,9⟩ ⟨212,44⟩ ⟨1,0⟩ 5))
private theorem c_135 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-950272) (-98304) (32768) (32768) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := .splitX3 t_134 t_135
private theorem c_136 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-983040) (-98304) (65536) (32768) t_136 = true := combine_splitX3 (by decide) c_134 c_135
private def t_137 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨124,-6⟩ ⟨1,0⟩ 6) (.leaf ⟨1,1⟩ ⟨128,-16⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨152,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨132,-10⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨144,-22⟩ ⟨1,0⟩ 4)) (.leaf ⟨-2,4⟩ ⟨154,32⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨0,1⟩ ⟨152,0⟩ ⟨1,0⟩ 7) (.leaf ⟨0,1⟩ ⟨150,16⟩ ⟨1,0⟩ 5)))
private theorem c_137 : checkTwoVarTree false (212992) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨122,-12⟩ ⟨1,0⟩ 4) (.leaf ⟨-1,4⟩ ⟨124,-10⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨164,0⟩ ⟨1,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,0⟩ 7) (.leaf ⟨0,0⟩ ⟨170,16⟩ ⟨1,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))
private theorem c_138 : checkTwoVarTree false (245760) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitX2 t_137 t_138
private theorem c_139 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_139 = true := combine_splitX2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨212,76⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨218,88⟩ ⟨1,0⟩ 4))
private theorem c_140 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-950272) (-32768) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX3 t_139 t_140
private theorem c_141 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-983040) (-32768) (65536) (32768) t_141 = true := combine_splitX3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitY3 t_136 t_141
private theorem c_142 : checkTwoVarTree false (229376) (999424) (32768) (16384) (-983040) (-65536) (65536) (65536) t_142 = true := combine_splitY3 (by decide) c_136 c_141
private def t_143 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,7⟩ ⟨32,0⟩ ⟨0,0⟩ 7)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨-2,4⟩ ⟨174,30⟩ ⟨1,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,7⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))
private theorem c_143 : checkTwoVarTree false (229376) (1032192) (32768) (16384) (-983040) (-65536) (65536) (65536) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := .splitY2 t_142 t_143
private theorem c_144 : checkTwoVarTree false (229376) (1015808) (32768) (32768) (-983040) (-65536) (65536) (65536) t_144 = true := combine_splitY2 (by decide) c_142 c_143
private def t_145 : TwoVarTree := .splitX2 t_127 t_144
private theorem c_145 : checkTwoVarTree false (196608) (1015808) (65536) (32768) (-983040) (-65536) (65536) (65536) t_145 = true := combine_splitX2 (by decide) c_127 c_144
private def t_146 : TwoVarTree := .splitY2 t_110 t_145
private theorem c_146 : checkTwoVarTree false (196608) (983040) (65536) (65536) (-983040) (-65536) (65536) (65536) t_146 = true := combine_splitY2 (by decide) c_110 c_145
private def t_147 : TwoVarTree := .splitX2 t_55 t_146
private theorem c_147 : checkTwoVarTree false (131072) (983040) (131072) (65536) (-983040) (-65536) (65536) (65536) t_147 = true := combine_splitX2 (by decide) c_55 c_146
private def t_148 : TwoVarTree := .splitY2 t_4 t_147
private theorem c_148 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-65536) (65536) (65536) t_148 = true := combine_splitY2 (by decide) c_4 c_147

def s2_tree_100 : TwoVarTree := t_148
theorem s2_cert_100 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-983040) (-65536) (65536) (65536) s2_tree_100 = true := c_148

end DualSmale
