import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-1015808) (-229376) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨124,44⟩ ⟨0,-4⟩ ⟨-1,0⟩ 3)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨118,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨118,2⟩ ⟨1,0⟩ 5))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨132,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨1,2⟩ ⟨134,-8⟩ ⟨1,0⟩ 4)))))
private theorem c_1 : checkTwoVarTree false (16384) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨128,-18⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨152,56⟩ ⟨0,1⟩ 3) (.leaf ⟨1,2⟩ ⟨116,-18⟩ ⟨1,0⟩ 3)))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,2⟩ ⟨136,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨116,-4⟩ ⟨1,0⟩ 4)))))
private theorem c_2 : checkTwoVarTree false (49152) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨138,-4⟩ ⟨1,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨170,4⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨128,-8⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨168,-20⟩ ⟨1,0⟩ 4))) (.leaf ⟨1,1⟩ ⟨170,0⟩ ⟨1,0⟩ 5)))
private theorem c_4 : checkTwoVarTree false (32768) (1032192) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨134,82⟩ ⟨0,1⟩ 6) (.splitY2 .skip (.splitY3 .skip (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨118,-8⟩ ⟨1,0⟩ 3))))))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨192,60⟩ ⟨1,1⟩ 4) (.splitY2 (.leaf ⟨0,2⟩ ⟨184,50⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 4)))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨122,-18⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨120,-16⟩ ⟨1,0⟩ 4)))))
private theorem c_6 : checkTwoVarTree false (81920) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 .skip (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨0,2⟩ ⟨184,58⟩ ⟨1,1⟩ 3)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨88,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨76,0⟩ ⟨1,0⟩ 7))))))
private theorem c_7 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨0,2⟩ ⟨192,42⟩ ⟨1,1⟩ 3) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨84,-16⟩ ⟨1,0⟩ 5) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨1,0⟩ 4)))))
private theorem c_8 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-1015808) (-245760) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,9⟩ ⟨136,-22⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨120,-14⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨116,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨92,-2⟩ ⟨1,0⟩ 6)))
private theorem c_9 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-1015808) (-212992) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-1015808) (-229376) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_7 t_10
private theorem c_11 : checkTwoVarTree false (114688) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitX2 t_6 t_11
private theorem c_12 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨142,-46⟩ ⟨1,0⟩ 6) (.leaf ⟨1,1⟩ ⟨136,-16⟩ ⟨1,0⟩ 6)) (.leaf ⟨1,3⟩ ⟨202,-58⟩ ⟨1,0⟩ 4))
private theorem c_13 : checkTwoVarTree false (81920) (1032192) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,2⟩ ⟨112,-2⟩ ⟨1,0⟩ 5) (.leaf ⟨0,2⟩ ⟨126,-18⟩ ⟨1,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨124,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨0,1⟩ ⟨108,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,1⟩ ⟨130,0⟩ ⟨1,0⟩ 5))) (.leaf ⟨0,1⟩ ⟨138,0⟩ ⟨1,0⟩ 6))
private theorem c_14 : checkTwoVarTree false (114688) (1032192) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := .splitX2 t_5 t_16
private theorem c_17 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-1015808) (-229376) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_5 c_16
private def t_18 : TwoVarTree := .splitY2 t_0 t_17
private theorem c_18 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-229376) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_0 c_17
private def t_19 : TwoVarTree := (.splitX2 (.leaf ⟨150,-4⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨160,52⟩ ⟨0,0⟩ ⟨-1,0⟩ 5))
private theorem c_19 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-950272) (-229376) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨140,30⟩ ⟨-2,-3⟩ ⟨-1,0⟩ 3) (.leaf ⟨144,36⟩ ⟨-2,-4⟩ ⟨-1,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_20 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-950272) (-229376) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨146,26⟩ ⟨-2,-6⟩ ⟨-1,0⟩ 4) (.splitY2 (.leaf ⟨144,2⟩ ⟨-3,-5⟩ ⟨-1,0⟩ 6) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨118,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨136,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨146,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨1,0⟩ 5)))) (.splitX2 (.leaf ⟨3,7⟩ ⟨218,-66⟩ ⟨1,0⟩ 4) (.leaf ⟨1,5⟩ ⟨218,-82⟩ ⟨1,0⟩ 4)))
private theorem c_21 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-950272) (-229376) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-950272) (-229376) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-229376) (32768) (32768) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX3 t_18 t_23
private theorem c_24 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-229376) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.splitX3 .skip (.leaf ⟨134,-42⟩ ⟨0,0⟩ ⟨0,1⟩ 2))))))))
private theorem c_25 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-1015808) (-163840) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1032192) (-180224) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨140,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨116,0⟩ ⟨1,0⟩ 5)) (.splitX2 (.leaf ⟨1,0⟩ ⟨128,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨120,2⟩ ⟨1,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨1,0⟩ 5))
private theorem c_27 : checkTwoVarTree false (16384) (999424) (16384) (16384) (-999424) (-180224) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨114,0⟩ ⟨1,0⟩ 8) (.leaf ⟨1,2⟩ ⟨120,-16⟩ ⟨1,0⟩ 6)) (.splitX2 (.leaf ⟨1,1⟩ ⟨144,2⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨160,-26⟩ ⟨1,0⟩ 3)))
private theorem c_28 : checkTwoVarTree false (49152) (999424) (16384) (16384) (-999424) (-180224) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-999424) (-180224) (16384) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-180224) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨132,0⟩ ⟨1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,4⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨132,-32⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨148,16⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,6⟩ ⟨1,0⟩ 4) (.leaf ⟨1,2⟩ ⟨148,-24⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨152,16⟩ ⟨1,0⟩ 5))))
private theorem c_31 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-147456) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree false (32768) (999424) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨154,0⟩ ⟨1,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨134,-38⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨146,14⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,3⟩ ⟨142,-16⟩ ⟨1,-1⟩ 7))) (.leaf ⟨1,0⟩ ⟨168,-48⟩ ⟨1,-1⟩ 7))
private theorem c_33 : checkTwoVarTree false (16384) (1032192) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨150,-6⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨168,16⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨146,14⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨178,32⟩ ⟨1,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨168,32⟩ ⟨1,0⟩ 4))
private theorem c_34 : checkTwoVarTree false (49152) (1032192) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (32768) (1032192) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨114,-16⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨114,-16⟩ ⟨1,0⟩ 7))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨116,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨116,0⟩ ⟨1,0⟩ 4)))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨140,-16⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,0⟩ 4))))
private theorem c_37 : checkTwoVarTree false (81920) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨112,-16⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨120,-14⟩ ⟨1,0⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,2⟩ ⟨102,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,2⟩ ⟨98,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,2⟩ ⟨120,-6⟩ ⟨1,0⟩ 4)))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨124,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨114,-2⟩ ⟨1,0⟩ 5))))
private theorem c_38 : checkTwoVarTree false (114688) (991232) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨130,-4⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨120,0⟩ ⟨1,0⟩ 4))) (.splitX3 (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨114,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨1,0⟩ 5)))
private theorem c_39 : checkTwoVarTree false (114688) (1007616) (16384) (8192) (-1015808) (-163840) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree false (114688) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_37 t_40
private theorem c_41 : checkTwoVarTree false (98304) (999424) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨1,0⟩ 5) (.leaf ⟨1,0⟩ ⟨156,-8⟩ ⟨1,0⟩ 5)) (.leaf ⟨1,1⟩ ⟨216,-52⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨134,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨0,1⟩ ⟨154,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨144,2⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,1⟩ ⟨156,16⟩ ⟨1,0⟩ 4)))
private theorem c_42 : checkTwoVarTree false (98304) (1032192) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_36 t_43
private theorem c_44 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-1015808) (-163840) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_36 c_43
private def t_45 : TwoVarTree := .splitY2 t_25 t_44
private theorem c_45 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-1015808) (-163840) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_25 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨144,30⟩ ⟨-3,-1⟩ ⟨-1,0⟩ 3) (.leaf ⟨144,12⟩ ⟨-3,-3⟩ ⟨-1,0⟩ 3)) (.leaf ⟨132,4⟩ ⟨-2,-3⟩ ⟨-1,0⟩ 3)) (.splitY2 (.leaf ⟨174,-58⟩ ⟨-3,-4⟩ ⟨0,1⟩ 3) (.leaf ⟨144,20⟩ ⟨-3,-4⟩ ⟨-1,0⟩ 4)))
private theorem c_46 : checkTwoVarTree false (65536) (950272) (65536) (32768) (-950272) (-163840) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,20⟩ ⟨-2,-5⟩ ⟨-1,0⟩ 3) (.leaf ⟨136,52⟩ ⟨-2,-4⟩ ⟨-1,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,84⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4))))
private theorem c_47 : checkTwoVarTree false (32768) (1015808) (32768) (32768) (-950272) (-163840) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨150,0⟩ ⟨1,0⟩ 5) (.leaf ⟨0,4⟩ ⟨172,12⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,2⟩ ⟨172,30⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6) (.leaf ⟨0,0⟩ ⟨174,16⟩ ⟨1,0⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨216,84⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨196,64⟩ ⟨1,0⟩ 4)))
private theorem c_48 : checkTwoVarTree false (98304) (1015808) (32768) (32768) (-950272) (-163840) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (65536) (1015808) (65536) (32768) (-950272) (-163840) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_46 t_49
private theorem c_50 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-950272) (-163840) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitX3 t_45 t_50
private theorem c_51 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-163840) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .splitY3 t_24 t_51
private theorem c_52 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_24 c_51

def s2_tree_97 : TwoVarTree := t_52
theorem s2_cert_97 : checkTwoVarTree false (65536) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) s2_tree_97 = true := c_52

end DualSmale
