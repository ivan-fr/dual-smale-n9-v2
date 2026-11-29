import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨144,20⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 3))) (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5)))))
private theorem c_0 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-983040) (-196608) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨110,58⟩ ⟨0,0⟩ ⟨-1,0⟩ 8)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨100,64⟩ ⟨0,-2⟩ ⟨-1,0⟩ 5)))) (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.leaf ⟨104,56⟩ ⟨0,-2⟩ ⟨-1,0⟩ 5)))))
private theorem c_1 : checkTwoVarTree false (-196608) (950272) (65536) (32768) (-1015808) (-229376) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨156,36⟩ ⟨1,-1⟩ 7)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨1,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨168,-2⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨134,4⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨154,26⟩ ⟨1,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨156,-6⟩ ⟨1,0⟩ 5)))
private theorem c_2 : checkTwoVarTree false (-229376) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨208,-44⟩ ⟨1,-1⟩ 5) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨190,-64⟩ ⟨0,-2⟩ 7) (.leaf ⟨1,0⟩ ⟨178,-50⟩ ⟨0,-2⟩ 5)) .skip))
private theorem c_3 : checkTwoVarTree false (-229376) (1032192) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-229376) (1015808) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨120,58⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨136,-2⟩ ⟨1,-1⟩ 3) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨102,22⟩ ⟨1,-1⟩ 5))))) (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨144,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨144,-12⟩ ⟨1,-1⟩ 3)))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨210,-62⟩ ⟨2,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨96,16⟩ ⟨1,-1⟩ 8))) (.leaf ⟨1,0⟩ ⟨160,-20⟩ ⟨1,-1⟩ 6)))
private theorem c_5 : checkTwoVarTree false (-180224) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨116,60⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitY2 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨146,50⟩ ⟨1,0⟩ 4)) (.leaf ⟨1,1⟩ ⟨152,56⟩ ⟨1,0⟩ 4)))) (.splitX3 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨154,56⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨100,56⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨158,60⟩ ⟨1,0⟩ 3)))) (.leaf ⟨1,1⟩ ⟨166,64⟩ ⟨1,0⟩ 4))))
private theorem c_6 : checkTwoVarTree false (-147456) (999424) (16384) (16384) (-1015808) (-229376) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-163840) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨186,76⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨178,16⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨1,1⟩ ⟨160,24⟩ ⟨1,0⟩ 8) (.leaf ⟨1,1⟩ ⟨188,24⟩ ⟨1,-1⟩ 4)))
private theorem c_8 : checkTwoVarTree false (-163840) (1032192) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree false (-163840) (1015808) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_4 t_9
private theorem c_10 : checkTwoVarTree false (-196608) (1015808) (65536) (32768) (-1015808) (-229376) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .splitY2 t_1 t_10
private theorem c_11 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-1015808) (-229376) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 6)
private theorem c_12 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-950272) (-229376) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-983040) (-229376) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨100,64⟩ ⟨0,-2⟩ ⟨-1,0⟩ 7)) (.splitX3 .skip (.leaf ⟨100,66⟩ ⟨0,-2⟩ ⟨-1,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨100,64⟩ ⟨0,-2⟩ ⟨-1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨102,-68⟩ ⟨-2,0⟩ ⟨0,1⟩ 3))))
private theorem c_14 : checkTwoVarTree false (-196608) (950272) (65536) (32768) (-1015808) (-163840) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨140,8⟩ ⟨1,0⟩ 6) (.leaf ⟨1,0⟩ ⟨150,-12⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨132,2⟩ ⟨1,0⟩ 6) (.leaf ⟨1,0⟩ ⟨168,2⟩ ⟨1,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨1,0⟩ 4))
private theorem c_15 : checkTwoVarTree false (-245760) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨156,10⟩ ⟨1,0⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨136,20⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨1,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨150,-10⟩ ⟨1,0⟩ 5))
private theorem c_16 : checkTwoVarTree false (-212992) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-229376) (999424) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨188,-62⟩ ⟨0,-2⟩ 6) (.splitY2 (.leaf ⟨1,0⟩ ⟨198,-28⟩ ⟨0,-2⟩ 6) .skip))
private theorem c_18 : checkTwoVarTree false (-229376) (1032192) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-229376) (1015808) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨150,-12⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨1,0⟩ 4))) (.splitY3 (.leaf ⟨1,0⟩ ⟨164,-14⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨152,-16⟩ ⟨1,0⟩ 5)))
private theorem c_20 : checkTwoVarTree false (-180224) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨142,64⟩ ⟨1,0⟩ 6)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨152,80⟩ ⟨1,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨150,64⟩ ⟨1,0⟩ 6) (.leaf ⟨1,1⟩ ⟨182,84⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨146,-20⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨150,70⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨170,40⟩ ⟨1,-1⟩ 3))))
private theorem c_21 : checkTwoVarTree false (-147456) (999424) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-163840) (999424) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨144,32⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨214,-62⟩ ⟨0,-2⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨170,32⟩ ⟨1,0⟩ 7) (.leaf ⟨1,1⟩ ⟨218,44⟩ ⟨1,-1⟩ 3)))
private theorem c_23 : checkTwoVarTree false (-163840) (1032192) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-163840) (1015808) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-196608) (1015808) (65536) (32768) (-1015808) (-163840) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY2 t_14 t_25
private theorem c_26 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-1015808) (-163840) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_14 c_25
private def t_27 : TwoVarTree := (.leaf ⟨116,4⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 5)
private theorem c_27 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-950272) (-163840) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-983040) (-163840) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY3 t_13 t_28
private theorem c_29 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) t_29 = true := combine_splitY3 (by decide) c_13 c_28
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-1015808) (-229376) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨116,58⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨116,60⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨116,60⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨116,60⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)))))
private theorem c_31 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-245760) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨146,-36⟩ ⟨1,-1⟩ 5)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨160,-32⟩ ⟨1,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨160,-36⟩ ⟨1,-1⟩ 5)) (.splitY3 (.splitX3 .skip (.leaf ⟨116,58⟩ ⟨0,-2⟩ ⟨-1,0⟩ 2)) (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨152,-56⟩ ⟨1,-1⟩ 4)) (.leaf ⟨120,60⟩ ⟨0,-4⟩ ⟨-1,0⟩ 5)))))
private theorem c_32 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-212992) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨192,-46⟩ ⟨1,-1⟩ 8) (.leaf ⟨1,0⟩ ⟨218,-8⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨166,-76⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨170,-62⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,0⟩ ⟨196,-48⟩ ⟨1,-1⟩ 4)))
private theorem c_34 : checkTwoVarTree false (-98304) (1032192) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨120,52⟩ ⟨0,-4⟩ ⟨-1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨120,52⟩ ⟨0,-4⟩ ⟨-1,0⟩ 2))))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨1,0⟩ 6)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨148,0⟩ ⟨1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨142,-12⟩ ⟨1,0⟩ 3))))))
private theorem c_36 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨166,-4⟩ ⟨1,0⟩ 7) (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨138,-32⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨184,32⟩ ⟨1,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨172,-30⟩ ⟨1,-1⟩ 5))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,2⟩ ⟨154,0⟩ ⟨1,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨150,14⟩ ⟨1,0⟩ 7)) (.leaf ⟨1,1⟩ ⟨188,24⟩ ⟨1,0⟩ 4)))
private theorem c_37 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-1015808) (-229376) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-1015808) (-229376) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_35 t_38
private theorem c_39 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-1015808) (-229376) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY2 t_30 t_39
private theorem c_40 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-1015808) (-229376) (32768) (32768) t_40 = true := combine_splitY2 (by decide) c_30 c_39
private def t_41 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨-2,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨144,8⟩ ⟨-2,-2⟩ ⟨-1,0⟩ 4) (.leaf ⟨144,36⟩ ⟨-2,-2⟩ ⟨-1,0⟩ 3)))
private theorem c_41 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-950272) (-229376) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitY2 (.leaf ⟨1,2⟩ ⟨192,-12⟩ ⟨1,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3))))
private theorem c_42 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-950272) (-229376) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨136,36⟩ ⟨-2,-2⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-2,-3⟩ ⟨-1,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨208,48⟩ ⟨1,0⟩ 3) (.leaf ⟨1,3⟩ ⟨190,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.leaf ⟨0,2⟩ ⟨202,48⟩ ⟨1,0⟩ 4) (.leaf ⟨0,2⟩ ⟨216,86⟩ ⟨1,0⟩ 3))))
private theorem c_43 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-950272) (-229376) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-950272) (-229376) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_41 t_44
private theorem c_45 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-950272) (-229376) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitX3 t_40 t_45
private theorem c_46 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-229376) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_40 c_45
private def t_47 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨116,-54⟩ ⟨0,0⟩ ⟨0,1⟩ 6))) .skip)
private theorem c_47 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-1015808) (-163840) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨174,-26⟩ ⟨1,-1⟩ 4)) (.leaf ⟨110,-56⟩ ⟨-2,-2⟩ ⟨0,1⟩ 3)) (.leaf ⟨1,0⟩ ⟨190,-24⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨120,64⟩ ⟨0,-4⟩ ⟨-1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨166,-44⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,0⟩ ⟨162,-56⟩ ⟨1,-1⟩ 3)))))
private theorem c_48 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-180224) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨156,66⟩ ⟨1,0⟩ 4)))) .skip) (.splitX2 (.splitY2 (.leaf ⟨108,-50⟩ ⟨-2,0⟩ ⟨0,1⟩ 3) (.leaf ⟨1,1⟩ ⟨188,72⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨110,-48⟩ ⟨-2,0⟩ ⟨0,1⟩ 4) (.leaf ⟨1,0⟩ ⟨186,-36⟩ ⟨1,0⟩ 3))))
private theorem c_49 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-147456) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨160,32⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨216,16⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨206,-74⟩ ⟨2,-2⟩ 7)) (.splitY3 (.leaf ⟨1,1⟩ ⟨188,2⟩ ⟨1,0⟩ 3) (.leaf ⟨1,1⟩ ⟨198,10⟩ ⟨1,0⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨170,-34⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,0⟩ ⟨206,-24⟩ ⟨1,0⟩ 3)))
private theorem c_51 : checkTwoVarTree false (-98304) (1032192) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,-58⟩ ⟨1,-1⟩ 6)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨160,-54⟩ ⟨1,-1⟩ 4))) (.leaf ⟨1,0⟩ ⟨164,-58⟩ ⟨1,-1⟩ 7)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨152,0⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨1,1⟩ ⟨136,6⟩ ⟨1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨1,1⟩ ⟨152,16⟩ ⟨1,0⟩ 5))))
private theorem c_53 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-180224) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨116,-38⟩ ⟨-2,-2⟩ ⟨0,1⟩ 5) (.leaf ⟨1,0⟩ ⟨124,-36⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨136,-18⟩ ⟨1,-1⟩ 3))) (.splitY2 (.splitX2 (.splitY2 (.splitY3 .skip (.leaf ⟨1,1⟩ ⟨96,-16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨1,1⟩ ⟨104,-18⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨132,-78⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨130,-28⟩ ⟨1,-1⟩ 6))))
private theorem c_54 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-147456) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨176,-64⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨184,-50⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,1⟩ ⟨188,-16⟩ ⟨1,-1⟩ 5))
private theorem c_56 : checkTwoVarTree false (-49152) (1032192) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨71,5⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨122,-16⟩ ⟨1,-1⟩ 8)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨122,-18⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨120,-20⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨148,-12⟩ ⟨1,-1⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨132,-16⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨130,0⟩ ⟨1,-1⟩ 7)))
private theorem c_57 : checkTwoVarTree false (-16384) (1032192) (16384) (16384) (-1015808) (-163840) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-1015808) (-163840) (32768) (32768) t_58 = true := combine_splitX2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitY2 t_55 t_58
private theorem c_59 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-1015808) (-163840) (32768) (32768) t_59 = true := combine_splitY2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitX2 t_52 t_59
private theorem c_60 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-1015808) (-163840) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_52 c_59
private def t_61 : TwoVarTree := .splitY2 t_47 t_60
private theorem c_61 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-1015808) (-163840) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_47 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨132,12⟩ ⟨-2,-2⟩ ⟨-1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitY2 (.leaf ⟨124,18⟩ ⟨-1,-5⟩ ⟨-1,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4))))
private theorem c_62 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-950272) (-163840) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-163840) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_46 t_63
private theorem c_64 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-196608) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_46 c_63
private def t_65 : TwoVarTree := .splitX2 t_29 t_64
private theorem c_65 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-983040) (-196608) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_29 c_64
private def t_66 : TwoVarTree := .splitY2 t_0 t_65
private theorem c_66 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-983040) (-196608) (65536) (65536) t_66 = true := combine_splitY2 (by decide) c_0 c_65
private def t_67 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_67 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-851968) (-196608) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-917504) (-196608) (131072) (65536) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨118,6⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 3)) (.splitX3 .skip (.leaf ⟨112,40⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨148,22⟩ ⟨-1,-1⟩ ⟨-1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3))))
private theorem c_69 : checkTwoVarTree false (-131072) (851968) (131072) (65536) (-983040) (-65536) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨100,-56⟩ ⟨-2,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨100,-52⟩ ⟨-2,0⟩ ⟨0,1⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨100,-64⟩ ⟨-2,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.leaf ⟨108,-56⟩ ⟨0,0⟩ ⟨0,1⟩ 3))))
private theorem c_70 : checkTwoVarTree false (-196608) (950272) (65536) (32768) (-1015808) (-98304) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨130,2⟩ ⟨1,0⟩ 6) (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨132,2⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨172,-16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨0,-1⟩ 5))
private theorem c_71 : checkTwoVarTree false (-245760) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨132,10⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,0⟩ ⟨162,-4⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨136,22⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨176,8⟩ ⟨1,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨1,0⟩ 6))
private theorem c_72 : checkTwoVarTree false (-212992) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree false (-229376) (999424) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨182,-56⟩ ⟨0,-1⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨180,-28⟩ ⟨1,0⟩ 3) .skip))
private theorem c_74 : checkTwoVarTree false (-229376) (1032192) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-229376) (1015808) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨160,-16⟩ ⟨1,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨140,32⟩ ⟨1,-2⟩ 4) .skip) (.leaf ⟨1,0⟩ ⟨176,-4⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨148,-16⟩ ⟨1,0⟩ 5) (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨1,0⟩ 5)))
private theorem c_76 : checkTwoVarTree false (-180224) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨164,90⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨114,20⟩ ⟨1,-2⟩ 5))) (.splitY3 (.leaf ⟨1,1⟩ ⟨154,80⟩ ⟨1,0⟩ 8) (.splitX3 (.leaf ⟨1,0⟩ ⟨152,4⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨188,40⟩ ⟨1,-2⟩ 3))))
private theorem c_77 : checkTwoVarTree false (-147456) (999424) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (-163840) (999424) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨202,-30⟩ ⟨0,-2⟩ 6) (.leaf ⟨1,1⟩ ⟨178,16⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨168,28⟩ ⟨1,-2⟩ 7) (.leaf ⟨1,1⟩ ⟨156,24⟩ ⟨1,-2⟩ 5)) (.leaf ⟨1,0⟩ ⟨212,-32⟩ ⟨0,-2⟩ 4)))
private theorem c_79 : checkTwoVarTree false (-163840) (1032192) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-163840) (1015808) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX2 t_75 t_80
private theorem c_81 : checkTwoVarTree false (-196608) (1015808) (65536) (32768) (-1015808) (-98304) (32768) (32768) t_81 = true := combine_splitX2 (by decide) c_75 c_80
private def t_82 : TwoVarTree := .splitY2 t_70 t_81
private theorem c_82 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-1015808) (-98304) (32768) (32768) t_82 = true := combine_splitY2 (by decide) c_70 c_81
private def t_83 : TwoVarTree := (.leaf ⟨132,12⟩ ⟨0,0⟩ ⟨-1,0⟩ 4)
private theorem c_83 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-950272) (-98304) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-983040) (-98304) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨98,0⟩ ⟨0,-1⟩ 5) .skip)) .skip)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4)) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨122,22⟩ ⟨1,-4⟩ 4) .skip)) .skip)) (.leaf ⟨100,-40⟩ ⟨0,0⟩ ⟨0,1⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨100,-46⟩ ⟨-2,0⟩ ⟨0,1⟩ 4)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨104,-22⟩ ⟨0,0⟩ ⟨0,1⟩ 3))))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))
private theorem c_85 : checkTwoVarTree false (-196608) (950272) (65536) (32768) (-983040) (-32768) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨162,-32⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨126,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨170,-32⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,0⟩ ⟨166,-16⟩ ⟨0,-1⟩ 5))
private theorem c_86 : checkTwoVarTree false (-245760) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,-2⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,0⟩ ⟨162,-16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨132,2⟩ ⟨1,0⟩ 4) (.leaf ⟨1,0⟩ ⟨132,10⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,0⟩ ⟨144,-16⟩ ⟨1,0⟩ 6))
private theorem c_87 : checkTwoVarTree false (-212992) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree false (-229376) (999424) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_89 : checkTwoVarTree false (-229376) (999424) (32768) (16384) (-950272) (-32768) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-229376) (999424) (32768) (16384) (-983040) (-32768) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨188,-48⟩ ⟨0,-1⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_91 : checkTwoVarTree false (-229376) (1032192) (32768) (16384) (-983040) (-32768) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-229376) (1015808) (32768) (32768) (-983040) (-32768) (65536) (32768) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨136,20⟩ ⟨1,-2⟩ 8) (.leaf ⟨1,0⟩ ⟨168,-16⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨136,22⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨168,-18⟩ ⟨0,-1⟩ 3))) (.leaf ⟨1,0⟩ ⟨164,8⟩ ⟨1,0⟩ 8))
private theorem c_93 : checkTwoVarTree false (-180224) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,1⟩ ⟨132,30⟩ ⟨1,-2⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨148,16⟩ ⟨0,-3⟩ 5) (.leaf ⟨1,0⟩ ⟨190,50⟩ ⟨2,-3⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨152,4⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨188,32⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨144,-12⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨108,0⟩ ⟨0,-1⟩ 3))))
private theorem c_94 : checkTwoVarTree false (-147456) (999424) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX2 t_93 t_94
private theorem c_95 : checkTwoVarTree false (-163840) (999424) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_95 = true := combine_splitX2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)
private theorem c_96 : checkTwoVarTree false (-163840) (999424) (32768) (16384) (-950272) (-32768) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX3 t_95 t_96
private theorem c_97 : checkTwoVarTree false (-163840) (999424) (32768) (16384) (-983040) (-32768) (65536) (32768) t_97 = true := combine_splitX3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨212,84⟩ ⟨2,-1⟩ 3) (.leaf ⟨1,1⟩ ⟨128,0⟩ ⟨0,-1⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨210,52⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨136,-2⟩ ⟨0,-1⟩ 4))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))
private theorem c_98 : checkTwoVarTree false (-163840) (1032192) (32768) (16384) (-983040) (-32768) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree false (-163840) (1015808) (32768) (32768) (-983040) (-32768) (65536) (32768) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX2 t_92 t_99
private theorem c_100 : checkTwoVarTree false (-196608) (1015808) (65536) (32768) (-983040) (-32768) (65536) (32768) t_100 = true := combine_splitX2 (by decide) c_92 c_99
private def t_101 : TwoVarTree := .splitY2 t_85 t_100
private theorem c_101 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-983040) (-32768) (65536) (32768) t_101 = true := combine_splitY2 (by decide) c_85 c_100
private def t_102 : TwoVarTree := .splitY3 t_84 t_101
private theorem c_102 : checkTwoVarTree false (-196608) (983040) (65536) (65536) (-983040) (-65536) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_84 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨116,-40⟩ ⟨0,0⟩ ⟨0,1⟩ 4))) (.splitX3 .skip (.leaf ⟨116,-32⟩ ⟨0,0⟩ ⟨0,1⟩ 5))) (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨112,-40⟩ ⟨-2,-2⟩ ⟨0,1⟩ 4) .skip)))))
private theorem c_103 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-1015808) (-98304) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨160,72⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨152,48⟩ ⟨1,0⟩ 4)))) (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨124,12⟩ ⟨1,-1⟩ 4))))) (.splitX2 (.splitY2 (.leaf ⟨108,-42⟩ ⟨-2,0⟩ ⟨0,1⟩ 3) (.leaf ⟨1,1⟩ ⟨198,66⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨110,-44⟩ ⟨-2,-2⟩ ⟨0,1⟩ 3) (.leaf ⟨1,1⟩ ⟨164,8⟩ ⟨1,-1⟩ 3))))
private theorem c_104 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-114688) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨156,52⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,16⟩ ⟨1,-1⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,16⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨118,4⟩ ⟨1,-1⟩ 4)))))
private theorem c_105 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1032192) (-81920) (16384) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨130,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨136,30⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,1⟩ ⟨172,24⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨128,16⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨188,16⟩ ⟨1,-1⟩ 3)))
private theorem c_106 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-999424) (-81920) (16384) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX3 t_105 t_106
private theorem c_107 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-81920) (32768) (16384) t_107 = true := combine_splitX3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitY3 t_104 t_107
private theorem c_108 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_108 = true := combine_splitY3 (by decide) c_104 c_107
private def t_109 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨152,16⟩ ⟨1,0⟩ 6) (.splitX3 (.leaf ⟨1,1⟩ ⟨136,8⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨206,0⟩ ⟨1,-1⟩ 3))) (.leaf ⟨1,1⟩ ⟨178,0⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨136,0⟩ ⟨1,-1⟩ 6) (.leaf ⟨1,1⟩ ⟨164,18⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,1⟩ ⟨218,2⟩ ⟨1,-1⟩ 4)))
private theorem c_109 : checkTwoVarTree false (-98304) (1032192) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY2 t_108 t_109
private theorem c_110 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_110 = true := combine_splitY2 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨112,-40⟩ ⟨-2,-2⟩ ⟨0,1⟩ 4) (.leaf ⟨1,0⟩ ⟨168,0⟩ ⟨1,-1⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨112,-16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨110,-16⟩ ⟨1,-1⟩ 5)) (.leaf ⟨1,1⟩ ⟨132,-8⟩ ⟨1,-1⟩ 5))))
private theorem c_111 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-114688) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨160,0⟩ ⟨1,-1⟩ 4)))) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨162,-22⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,0⟩ ⟨184,8⟩ ⟨1,-1⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨112,-24⟩ ⟨-2,-2⟩ ⟨0,1⟩ 5) (.leaf ⟨1,1⟩ ⟨126,-14⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨66,0⟩ ⟨1,-1⟩ 7))))
private theorem c_112 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-81920) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY3 t_111 t_112
private theorem c_113 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_113 = true := combine_splitY3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨182,-34⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨172,30⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,0⟩ ⟨180,0⟩ ⟨1,-1⟩ 6)) (.leaf ⟨1,2⟩ ⟨196,22⟩ ⟨1,-1⟩ 4))
private theorem c_114 : checkTwoVarTree false (-49152) (1032192) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨134,-16⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨204,-16⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨1,1⟩ ⟨66,2⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,3⟩ ⟨152,0⟩ ⟨1,-2⟩ 6))) (.splitY3 (.leaf ⟨1,1⟩ ⟨162,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨182,-20⟩ ⟨1,-2⟩ 6)))
private theorem c_115 : checkTwoVarTree false (-16384) (1032192) (16384) (16384) (-1015808) (-98304) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-1015808) (-98304) (32768) (32768) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitY2 t_113 t_116
private theorem c_117 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-1015808) (-98304) (32768) (32768) t_117 = true := combine_splitY2 (by decide) c_113 c_116
private def t_118 : TwoVarTree := .splitX2 t_110 t_117
private theorem c_118 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-1015808) (-98304) (32768) (32768) t_118 = true := combine_splitX2 (by decide) c_110 c_117
private def t_119 : TwoVarTree := .splitY2 t_103 t_118
private theorem c_119 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-1015808) (-98304) (32768) (32768) t_119 = true := combine_splitY2 (by decide) c_103 c_118
private def t_120 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4))))
private theorem c_120 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-950272) (-98304) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX3 t_119 t_120
private theorem c_121 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-98304) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_119 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 5))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨100,-20⟩ ⟨-2,-2⟩ ⟨0,1⟩ 3) (.leaf ⟨102,-22⟩ ⟨-2,-2⟩ ⟨0,1⟩ 4)))))
private theorem c_122 : checkTwoVarTree false (-98304) (950272) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨112,-22⟩ ⟨-2,-2⟩ ⟨0,1⟩ 3) (.leaf ⟨110,-18⟩ ⟨-2,-2⟩ ⟨0,1⟩ 4)) (.splitY3 .skip (.leaf ⟨110,-22⟩ ⟨0,0⟩ ⟨0,1⟩ 6))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨102,-22⟩ ⟨-2,-2⟩ ⟨0,1⟩ 4) (.leaf ⟨104,-18⟩ ⟨-2,-2⟩ ⟨0,1⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨120,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨118,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))))))
private theorem c_123 : checkTwoVarTree false (-32768) (950272) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX2 t_122 t_123
private theorem c_124 : checkTwoVarTree false (-65536) (950272) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_124 = true := combine_splitX2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨160,54⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,16⟩ ⟨1,-1⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,16⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,12⟩ ⟨1,-1⟩ 4))))) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨138,24⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨168,16⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨132,16⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨196,18⟩ ⟨1,-1⟩ 3))))
private theorem c_125 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-49152) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,16⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨138,16⟩ ⟨1,-1⟩ 4)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨132,12⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨136,12⟩ ⟨1,-2⟩ 4))))) (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨140,24⟩ ⟨1,-1⟩ 5) (.leaf ⟨1,1⟩ ⟨166,12⟩ ⟨1,-1⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨154,40⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨204,24⟩ ⟨1,-1⟩ 3))))
private theorem c_126 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-16384) (32768) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY3 t_125 t_126
private theorem c_127 : checkTwoVarTree false (-98304) (999424) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_127 = true := combine_splitY3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨216,56⟩ ⟨2,-3⟩ 4) (.leaf ⟨1,1⟩ ⟨152,-16⟩ ⟨1,-1⟩ 5)) (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨156,14⟩ ⟨1,-1⟩ 5) (.splitX3 (.leaf ⟨1,1⟩ ⟨144,12⟩ ⟨1,-1⟩ 4) (.leaf ⟨1,0⟩ ⟨218,-40⟩ ⟨0,-2⟩ 3))) (.leaf ⟨1,1⟩ ⟨218,16⟩ ⟨1,-1⟩ 4)))
private theorem c_128 : checkTwoVarTree false (-98304) (1032192) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree false (-98304) (1015808) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨164,48⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨172,32⟩ ⟨1,0⟩ 4)))) (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨134,-8⟩ ⟨1,-2⟩ 3) .skip)))))
private theorem c_130 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1032192) (-49152) (16384) (16384) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨172,40⟩ ⟨1,0⟩ 3) (.leaf ⟨1,0⟩ ⟨172,-8⟩ ⟨1,-1⟩ 3)) (.leaf ⟨1,2⟩ ⟨180,32⟩ ⟨1,-1⟩ 3))
private theorem c_131 : checkTwoVarTree false (-49152) (999424) (16384) (16384) (-999424) (-49152) (16384) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨118,-14⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨140,-12⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨118,-22⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨138,-20⟩ ⟨1,-2⟩ 3))) (.splitX2 (.leaf ⟨1,1⟩ ⟨156,-4⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨172,-16⟩ ⟨1,-2⟩ 3)))
private theorem c_132 : checkTwoVarTree false (-16384) (999424) (16384) (16384) (-999424) (-49152) (16384) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX2 t_131 t_132
private theorem c_133 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-999424) (-49152) (16384) (16384) t_133 = true := combine_splitX2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX3 t_130 t_133
private theorem c_134 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-49152) (32768) (16384) t_134 = true := combine_splitX3 (by decide) c_130 c_133
private def t_135 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨176,40⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨176,52⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,1⟩ ⟨138,-4⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨144,-8⟩ ⟨1,-2⟩ 4)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨160,-6⟩ ⟨1,0⟩ 2) (.splitY2 .skip (.leaf ⟨1,1⟩ ⟨160,-6⟩ ⟨1,-2⟩ 3)))))))
private theorem c_135 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1032192) (-16384) (16384) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨170,48⟩ ⟨1,0⟩ 4) (.leaf ⟨1,1⟩ ⟨212,80⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨142,-4⟩ ⟨1,-2⟩ 4) (.leaf ⟨1,1⟩ ⟨144,-8⟩ ⟨1,-2⟩ 5)) (.leaf ⟨1,1⟩ ⟨200,-8⟩ ⟨1,-2⟩ 4)))
private theorem c_136 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-999424) (-16384) (16384) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX3 t_135 t_136
private theorem c_137 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-16384) (32768) (16384) t_137 = true := combine_splitX3 (by decide) c_135 c_136
private def t_138 : TwoVarTree := .splitY3 t_134 t_137
private theorem c_138 : checkTwoVarTree false (-32768) (999424) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_138 = true := combine_splitY3 (by decide) c_134 c_137
private def t_139 : TwoVarTree := (.splitY2 (.leaf ⟨1,1⟩ ⟨194,40⟩ ⟨1,0⟩ 5) (.leaf ⟨1,1⟩ ⟨218,88⟩ ⟨1,0⟩ 3))
private theorem c_139 : checkTwoVarTree false (-49152) (1032192) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,1⟩ ⟨66,2⟩ ⟨1,-1⟩ 3) (.leaf ⟨1,3⟩ ⟨190,6⟩ ⟨1,-2⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨1,1⟩ ⟨160,-4⟩ ⟨1,-2⟩ 3) (.leaf ⟨1,1⟩ ⟨148,0⟩ ⟨1,-2⟩ 4)) (.leaf ⟨1,3⟩ ⟨206,14⟩ ⟨1,-3⟩ 4))) (.splitY3 (.leaf ⟨1,1⟩ ⟨178,0⟩ ⟨1,-2⟩ 6) (.leaf ⟨1,1⟩ ⟨204,8⟩ ⟨1,-2⟩ 4)))
private theorem c_140 : checkTwoVarTree false (-16384) (1032192) (16384) (16384) (-1015808) (-32768) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX2 t_139 t_140
private theorem c_141 : checkTwoVarTree false (-32768) (1032192) (32768) (16384) (-1015808) (-32768) (32768) (32768) t_141 = true := combine_splitX2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitY2 t_138 t_141
private theorem c_142 : checkTwoVarTree false (-32768) (1015808) (32768) (32768) (-1015808) (-32768) (32768) (32768) t_142 = true := combine_splitY2 (by decide) c_138 c_141
private def t_143 : TwoVarTree := .splitX2 t_129 t_142
private theorem c_143 : checkTwoVarTree false (-65536) (1015808) (65536) (32768) (-1015808) (-32768) (32768) (32768) t_143 = true := combine_splitX2 (by decide) c_129 c_142
private def t_144 : TwoVarTree := .splitY2 t_124 t_143
private theorem c_144 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-1015808) (-32768) (32768) (32768) t_144 = true := combine_splitY2 (by decide) c_124 c_143
private def t_145 : TwoVarTree := (.leaf ⟨144,-56⟩ ⟨0,0⟩ ⟨0,1⟩ 3)
private theorem c_145 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-950272) (-32768) (32768) (32768) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitX3 t_144 t_145
private theorem c_146 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-32768) (65536) (32768) t_146 = true := combine_splitX3 (by decide) c_144 c_145
private def t_147 : TwoVarTree := .splitY3 t_121 t_146
private theorem c_147 : checkTwoVarTree false (-65536) (983040) (65536) (65536) (-983040) (-65536) (65536) (65536) t_147 = true := combine_splitY3 (by decide) c_121 c_146
private def t_148 : TwoVarTree := .splitX2 t_102 t_147
private theorem c_148 : checkTwoVarTree false (-131072) (983040) (131072) (65536) (-983040) (-65536) (65536) (65536) t_148 = true := combine_splitX2 (by decide) c_102 c_147
private def t_149 : TwoVarTree := .splitY2 t_69 t_148
private theorem c_149 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-983040) (-65536) (65536) (65536) t_149 = true := combine_splitY2 (by decide) c_69 c_148
private def t_150 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_150 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-851968) (-65536) (65536) (65536) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitX3 t_149 t_150
private theorem c_151 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-917504) (-65536) (131072) (65536) t_151 = true := combine_splitX3 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .splitY3 t_68 t_151
private theorem c_152 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-917504) (-131072) (131072) (131072) t_152 = true := combine_splitY3 (by decide) c_68 c_151

def s2_tree_57 : TwoVarTree := t_152
theorem s2_cert_57 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (-917504) (-131072) (131072) (131072) s2_tree_57 = true := c_152

end DualSmale
