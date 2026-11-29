import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨110,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨104,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨152,-28⟩ ⟨1,-2⟩ 6))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨114,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,0⟩ ⟨168,-36⟩ ⟨1,-2⟩ 3)))))))))
private theorem c_0 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-1015808) (32768) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 5))) (.splitY3 (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,-10⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,-16⟩ ⟨1,-1⟩ 5))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨130,-4⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨164,-36⟩ ⟨1,-2⟩ 6)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨148,-20⟩ ⟨1,-1⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨168,4⟩ ⟨1,0⟩ 3))))))))
private theorem c_1 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-1015808) (32768) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-1015808) (32768) (32768) (32768) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨156,-16⟩ ⟨1,-2⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,-12⟩ ⟨1,-1⟩ 3)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨158,0⟩ ⟨1,-1⟩ 4)))))
private theorem c_3 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1032192) (16384) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,-10⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨134,0⟩ ⟨1,-1⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨162,-10⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,2⟩ ⟨136,-20⟩ ⟨1,-2⟩ 5)) (.leaf ⟨1,1⟩ ⟨180,16⟩ ⟨1,-1⟩ 4)))
private theorem c_4 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-999424) (16384) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (16384) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨176,20⟩ ⟨1,0⟩ 2)))) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨134,-12⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨158,-10⟩ ⟨1,0⟩ 3)))))
private theorem c_6 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1032192) (49152) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨148,-10⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨178,14⟩ ⟨1,-2⟩ 4)) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,2⟩ ⟨112,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,2⟩ ⟨140,-4⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,0⟩ ⟨152,-20⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,1⟩ ⟨196,-8⟩ ⟨1,-2⟩ 4)))
private theorem c_7 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-999424) (49152) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (49152) (32768) (16384) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (32768) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨134,-2⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨194,-4⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨180,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨206,42⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨1,2⟩ ⟨142,-6⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,2⟩ ⟨218,8⟩ ⟨1,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨208,0⟩ ⟨1,0⟩ 3)))
private theorem c_10 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-1015808) (32768) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-1015808) (32768) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨158,-32⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨136,-26⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨130,-32⟩ ⟨1,-1⟩ 4)))) (.splitX2 (.splitY2 (.leaf ⟨3,6⟩ ⟨158,-18⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨210,-50⟩ ⟨1,-2⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨152,-24⟩ ⟨1,-1⟩ 7) (.leaf ⟨1,1⟩ ⟨164,0⟩ ⟨1,-1⟩ 4))))
private theorem c_12 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (16384) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨146,-16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,2⟩ ⟨168,-32⟩ ⟨1,-2⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨160,-20⟩ ⟨1,-2⟩ 6)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨158,-20⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨1,-1⟩ 4)))))
private theorem c_13 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1032192) (49152) (16384) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨148,-16⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨138,-2⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨218,-34⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨148,-8⟩ ⟨1,-1⟩ 8) (.splitX2 (.leaf ⟨1,1⟩ ⟨174,-20⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨160,16⟩ ⟨1,-1⟩ 3))))
private theorem c_14 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-999424) (49152) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (49152) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY3 t_12 t_15
private theorem c_16 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (32768) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨182,-42⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,4⟩ ⟨218,-52⟩ ⟨1,-2⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨206,-40⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨218,4⟩ ⟨1,-2⟩ 3))) (.leaf ⟨3,4⟩ ⟨202,-58⟩ ⟨1,-1⟩ 3))
private theorem c_17 : checkTwoVarTree true (81920) (1032192) (16384) (16384) (-1015808) (32768) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨164,-16⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨162,-2⟩ ⟨1,-1⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨164,14⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨146,-4⟩ ⟨1,-2⟩ 8)))
private theorem c_18 : checkTwoVarTree true (114688) (1032192) (16384) (16384) (-1015808) (32768) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-1015808) (32768) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-1015808) (32768) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .splitX2 t_11 t_20
private theorem c_21 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-1015808) (32768) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_11 c_20
private def t_22 : TwoVarTree := .splitY2 t_2 t_21
private theorem c_22 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-1015808) (32768) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_2 c_21
private def t_23 : TwoVarTree := (.leaf ⟨134,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 5)
private theorem c_23 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-950272) (32768) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨194,12⟩ ⟨1,-2⟩ 8) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 8) (.leaf ⟨0,1⟩ ⟨210,76⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 6)))
private theorem c_24 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-950272) (32768) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨3,9⟩ ⟨218,-50⟩ ⟨1,-1⟩ 6) (.leaf ⟨0,1⟩ ⟨190,24⟩ ⟨1,-2⟩ 5)) (.splitY2 (.leaf ⟨0,1⟩ ⟨186,16⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 2)))
private theorem c_25 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-950272) (32768) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-950272) (32768) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-950272) (32768) (32768) (32768) t_27 = true := combine_splitY2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitX3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (32768) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨130,-4⟩ ⟨1,-2⟩ 4)))) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨164,-28⟩ ⟨1,-2⟩ 8))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨174,-18⟩ ⟨1,-1⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨142,-4⟩ ⟨1,-1⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨158,-20⟩ ⟨1,-1⟩ 4))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨170,-24⟩ ⟨1,-2⟩ 3)))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨144,0⟩ ⟨1,-1⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨146,0⟩ ⟨1,-1⟩ 4)))))))))
private theorem c_29 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-1015808) (98304) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨138,0⟩ ⟨1,-2⟩ 6))) .skip)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨126,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨202,38⟩ ⟨2,-3⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨206,8⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,1⟩ ⟨92,-38⟩ ⟨0,-1⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨170,-12⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,2⟩ ⟨138,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨1,1⟩ ⟨164,14⟩ ⟨1,-2⟩ 4))))
private theorem c_30 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (81920) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨134,24⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨186,52⟩ ⟨2,-3⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨84,-80⟩ ⟨0,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨154,-4⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨100,-44⟩ ⟨0,-1⟩ 4))))
private theorem c_31 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (114688) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-1015808) (98304) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.leaf ⟨1,1⟩ ⟨154,4⟩ ⟨1,-1⟩ 7) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨188,4⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨0,1⟩ ⟨100,48⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨138,-74⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,1⟩ ⟨128,-70⟩ ⟨0,-1⟩ 5)))
private theorem c_33 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-1015808) (98304) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-1015808) (98304) (32768) (32768) t_34 = true := combine_splitY2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨162,-16⟩ ⟨1,-2⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨134,-4⟩ ⟨2,-2⟩ 3)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,0⟩ ⟨1,-1⟩ 4))))) (.splitX2 (.splitY2 (.leaf ⟨3,4⟩ ⟨194,-34⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-30⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,-1⟩ 7) (.leaf ⟨1,1⟩ ⟨146,-4⟩ ⟨1,-2⟩ 6))))
private theorem c_35 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (81920) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨162,-8⟩ ⟨1,-2⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨1,-1⟩ 4))))) (.splitX2 (.leaf ⟨1,0⟩ ⟨124,4⟩ ⟨1,-1⟩ 6) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,-2⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨188,-12⟩ ⟨1,-1⟩ 3))))
private theorem c_36 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (114688) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (98304) (999424) (32768) (16384) (-1015808) (98304) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨206,-30⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨182,14⟩ ⟨1,0⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨152,16⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨182,-12⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨182,-4⟩ ⟨1,-1⟩ 3)))
private theorem c_38 : checkTwoVarTree true (98304) (1032192) (32768) (16384) (-1015808) (98304) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-1015808) (98304) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_34 t_39
private theorem c_40 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-1015808) (98304) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_34 c_39
private def t_41 : TwoVarTree := .splitY2 t_29 t_40
private theorem c_41 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-1015808) (98304) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_29 c_40
private def t_42 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.splitY3 (.leaf ⟨120,-24⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 5)))
private theorem c_42 : checkTwoVarTree true (32768) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨118,-8⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 6)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.splitX3 (.leaf ⟨1,1⟩ ⟨66,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,3⟩ ⟨216,6⟩ ⟨0,-3⟩ 4))))
private theorem c_43 : checkTwoVarTree true (16384) (966656) (16384) (16384) (-950272) (98304) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 6)) (.leaf ⟨1,1⟩ ⟨194,28⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨1,1⟩ ⟨154,18⟩ ⟨1,-1⟩ 4)))
private theorem c_44 : checkTwoVarTree true (49152) (966656) (16384) (16384) (-950272) (98304) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (32768) (966656) (32768) (16384) (-950272) (98304) (32768) (32768) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (32768) (950272) (32768) (32768) (-950272) (98304) (32768) (32768) t_46 = true := combine_splitY2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitY3 (.leaf ⟨122,-12⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_47 : checkTwoVarTree true (81920) (933888) (16384) (16384) (-950272) (98304) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.leaf ⟨124,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 6)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨1,3⟩ ⟨126,-16⟩ ⟨1,-2⟩ 4))))) (.leaf ⟨140,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 1)))
private theorem c_48 : checkTwoVarTree true (114688) (933888) (16384) (16384) (-950272) (98304) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (98304) (933888) (32768) (16384) (-950272) (98304) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨152,-8⟩ ⟨1,-2⟩ 5) (.leaf ⟨1,1⟩ ⟨152,-16⟩ ⟨1,-2⟩ 5)) (.leaf ⟨128,0⟩ ⟨2,-27⟩ ⟨0,0⟩ 3))) (.leaf ⟨3,6⟩ ⟨218,-50⟩ ⟨1,-1⟩ 6))
private theorem c_50 : checkTwoVarTree true (81920) (966656) (16384) (16384) (-950272) (98304) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨154,-18⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨130,-16⟩ ⟨1,-2⟩ 6)) (.leaf ⟨1,1⟩ ⟨180,32⟩ ⟨1,-1⟩ 3))) (.leaf ⟨2,3⟩ ⟨208,-8⟩ ⟨1,0⟩ 4))
private theorem c_51 : checkTwoVarTree true (114688) (966656) (16384) (16384) (-950272) (98304) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (98304) (966656) (32768) (16384) (-950272) (98304) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_49 t_52
private theorem c_53 : checkTwoVarTree true (98304) (950272) (32768) (32768) (-950272) (98304) (32768) (32768) t_53 = true := combine_splitY2 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitX2 t_46 t_53
private theorem c_54 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-950272) (98304) (32768) (32768) t_54 = true := combine_splitX2 (by decide) c_46 c_53
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨120,-52⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,3⟩ ⟨180,0⟩ ⟨0,-5⟩ 7) (.leaf ⟨1,1⟩ ⟨202,-24⟩ ⟨0,-3⟩ 3)) (.leaf ⟨0,3⟩ ⟨194,28⟩ ⟨0,-3⟩ 3))) (.leaf ⟨1,3⟩ ⟨218,0⟩ ⟨0,-3⟩ 5)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,38⟩ ⟨1,-2⟩ 8) (.leaf ⟨5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_55 : checkTwoVarTree true (32768) (999424) (32768) (16384) (-950272) (98304) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-3⟩ 5) (.leaf ⟨5,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_56 : checkTwoVarTree true (32768) (1032192) (32768) (16384) (-950272) (98304) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-950272) (98304) (32768) (32768) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨2,3⟩ ⟨218,-74⟩ ⟨1,0⟩ 4) (.splitY2 (.leaf ⟨1,1⟩ ⟨192,40⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,1⟩ ⟨206,72⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5)))
private theorem c_58 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-950272) (98304) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-950272) (98304) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY2 t_54 t_59
private theorem c_60 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-950272) (98304) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_54 c_59
private def t_61 : TwoVarTree := .splitX3 t_41 t_60
private theorem c_61 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (98304) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_41 c_60
private def t_62 : TwoVarTree := .splitY3 t_28 t_61
private theorem c_62 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (65536) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_28 c_61

def s3_tree_185 : TwoVarTree := t_62
theorem s3_cert_185 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-983040) (65536) (65536) (65536) s3_tree_185 = true := c_62

end DualSmale
