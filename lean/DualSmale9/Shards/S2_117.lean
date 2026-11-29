import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨192,-32⟩ ⟨0,-1⟩ ⟨0,1⟩ 3)) (.splitY2 .skip (.leaf ⟨176,-16⟩ ⟨0,-1⟩ ⟨0,1⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leaf ⟨218,-72⟩ ⟨-1,0⟩ ⟨0,0⟩ 6)))) (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨212,-84⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)))))))
private theorem c_0 : checkTwoVarTree false (262144) (655360) (262144) (131072) (262144) (-917504) (262144) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨218,-90⟩ ⟨0,-1⟩ ⟨1,0⟩ 3)) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨164,16⟩ ⟨0,-1⟩ ⟨0,1⟩ 3)))) (.splitX3 (.splitY2 .skip (.leaf ⟨218,82⟩ ⟨0,-1⟩ ⟨0,1⟩ 4)) (.splitY2 .skip (.splitX2 (.leaf ⟨198,32⟩ ⟨0,-1⟩ ⟨0,1⟩ 3) (.leaf ⟨154,72⟩ ⟨0,-1⟩ ⟨0,1⟩ 3)))))
private theorem c_1 : checkTwoVarTree false (131072) (851968) (131072) (65536) (131072) (-983040) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨210,26⟩ ⟨0,-2⟩ ⟨1,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨186,-16⟩ ⟨0,-3⟩ ⟨1,0⟩ 8)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 1)))
private theorem c_2 : checkTwoVarTree false (65536) (983040) (65536) (65536) (65536) (-983040) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨158,90⟩ ⟨1,0⟩ ⟨0,1⟩ 2) (.splitY2 (.leaf ⟨218,90⟩ ⟨1,-1⟩ ⟨0,1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 1))
private theorem c_3 : checkTwoVarTree false (196608) (983040) (65536) (65536) (65536) (-983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (131072) (983040) (131072) (65536) (65536) (-983040) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨190,-90⟩ ⟨0,-1⟩ ⟨1,1⟩ 2) (.leaf ⟨122,8⟩ ⟨0,-1⟩ ⟨0,1⟩ 4)) (.splitX2 (.leaf ⟨158,-90⟩ ⟨0,-1⟩ ⟨1,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨218,-70⟩ ⟨0,-1⟩ ⟨-1,4⟩ 4)))) (.leaf ⟨218,-90⟩ ⟨0,-1⟩ ⟨1,0⟩ 3))
private theorem c_5 : checkTwoVarTree false (131072) (983040) (131072) (65536) (196608) (-983040) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (131072) (983040) (131072) (65536) (131072) (-983040) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree false (131072) (917504) (131072) (131072) (131072) (-983040) (131072) (65536) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_8 : checkTwoVarTree false (131072) (917504) (131072) (131072) (131072) (-851968) (131072) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (131072) (917504) (131072) (131072) (131072) (-917504) (131072) (131072) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨218,84⟩ ⟨0,-1⟩ ⟨0,1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨218,-24⟩ ⟨0,-1⟩ ⟨0,1⟩ 3))
private theorem c_10 : checkTwoVarTree false (327680) (851968) (65536) (65536) (131072) (-983040) (131072) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨148,-28⟩ ⟨0,-1⟩ ⟨0,1⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX2 (.leaf ⟨130,0⟩ ⟨0,-1⟩ ⟨0,1⟩ 3) (.leaf ⟨104,0⟩ ⟨0,-1⟩ ⟨0,1⟩ 4)) (.leaf ⟨200,-90⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY2 (.leaf ⟨218,56⟩ ⟨1,-2⟩ ⟨0,1⟩ 2) (.leaf ⟨154,-48⟩ ⟨0,-1⟩ ⟨0,1⟩ 7)))
private theorem c_11 : checkTwoVarTree false (458752) (851968) (65536) (65536) (131072) (-983040) (131072) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (393216) (851968) (131072) (65536) (131072) (-983040) (131072) (65536) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_13 : checkTwoVarTree false (393216) (851968) (131072) (65536) (131072) (-851968) (131072) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (393216) (851968) (131072) (65536) (131072) (-917504) (131072) (131072) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨218,22⟩ ⟨1,-2⟩ ⟨1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 1)) (.splitY3 (.leaf ⟨218,-60⟩ ⟨0,-1⟩ ⟨1,2⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) (.splitY2 (.leaf ⟨190,-90⟩ ⟨0,-2⟩ ⟨1,1⟩ 5) .skip))
private theorem c_15 : checkTwoVarTree false (393216) (983040) (131072) (65536) (65536) (-983040) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨218,-90⟩ ⟨0,-1⟩ ⟨1,2⟩ 3) (.leaf ⟨160,-32⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,3⟩ 4) (.leaf ⟨184,-56⟩ ⟨0,0⟩ ⟨0,1⟩ 3)))
private theorem c_16 : checkTwoVarTree false (393216) (983040) (131072) (65536) (196608) (-983040) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (393216) (983040) (131072) (65536) (131072) (-983040) (131072) (65536) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_18 : checkTwoVarTree false (393216) (983040) (131072) (65536) (131072) (-851968) (131072) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (393216) (983040) (131072) (65536) (131072) (-917504) (131072) (131072) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_14 t_19
private theorem c_20 : checkTwoVarTree false (393216) (917504) (131072) (131072) (131072) (-917504) (131072) (131072) t_20 = true := combine_splitY2 (by decide) c_14 c_19
private def t_21 : TwoVarTree := .splitX2 t_9 t_20
private theorem c_21 : checkTwoVarTree false (262144) (917504) (262144) (131072) (131072) (-917504) (131072) (131072) t_21 = true := combine_splitX2 (by decide) c_9 c_20
private def t_22 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_22 : checkTwoVarTree false (131072) (851968) (131072) (65536) (393216) (-983040) (131072) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨218,60⟩ ⟨1,-2⟩ ⟨0,1⟩ 7)) (.splitY2 (.splitX2 (.leaf ⟨146,-18⟩ ⟨0,-1⟩ ⟨0,2⟩ 3) (.leaf ⟨140,8⟩ ⟨0,-1⟩ ⟨0,1⟩ 3)) (.leaf ⟨218,34⟩ ⟨1,0⟩ ⟨1,2⟩ 2))) (.splitY3 .skip (.leaf ⟨190,90⟩ ⟨1,-1⟩ ⟨0,2⟩ 5)))
private theorem c_23 : checkTwoVarTree false (65536) (983040) (65536) (65536) (393216) (-983040) (131072) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 2) (.leaf ⟨192,56⟩ ⟨1,0⟩ ⟨-1,4⟩ 2)) (.leaf ⟨218,90⟩ ⟨1,-2⟩ ⟨0,1⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,-3⟩ ⟨0,0⟩ 4)))
private theorem c_24 : checkTwoVarTree false (196608) (983040) (65536) (65536) (393216) (-983040) (131072) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (131072) (983040) (131072) (65536) (393216) (-983040) (131072) (65536) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree false (131072) (917504) (131072) (131072) (393216) (-983040) (131072) (65536) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨212,90⟩ ⟨0,-1⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨204,12⟩ ⟨0,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨202,64⟩ ⟨0,-1⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨218,90⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨160,16⟩ ⟨0,-1⟩ ⟨0,0⟩ 3))))
private theorem c_27 : checkTwoVarTree false (131072) (851968) (131072) (65536) (393216) (-851968) (131072) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨174,88⟩ ⟨1,-1⟩ ⟨0,2⟩ 4) (.splitY2 (.leaf ⟨142,-6⟩ ⟨0,-1⟩ ⟨0,2⟩ 3) (.leaf ⟨218,-48⟩ ⟨0,-1⟩ ⟨1,2⟩ 3))))
private theorem c_28 : checkTwoVarTree false (131072) (983040) (131072) (65536) (393216) (-851968) (131072) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree false (131072) (917504) (131072) (131072) (393216) (-851968) (131072) (65536) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_26 t_29
private theorem c_30 : checkTwoVarTree false (131072) (917504) (131072) (131072) (393216) (-917504) (131072) (131072) t_30 = true := combine_splitY3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨212,72⟩ ⟨0,-1⟩ ⟨0,1⟩ 5) (.splitY2 .skip (.leaf ⟨144,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY2 (.leaf ⟨184,-32⟩ ⟨0,-1⟩ ⟨0,1⟩ 3) (.leaf ⟨208,76⟩ ⟨0,-1⟩ ⟨0,1⟩ 2)) (.splitY2 (.leaf ⟨168,-16⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨152,16⟩ ⟨0,-1⟩ ⟨0,1⟩ 2))))
private theorem c_31 : checkTwoVarTree false (393216) (851968) (131072) (65536) (393216) (-983040) (131072) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨1,-3⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨204,-80⟩ ⟨0,-1⟩ ⟨0,4⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,6⟩ 4))) (.leaf ⟨212,-84⟩ ⟨0,-1⟩ ⟨1,1⟩ 2)) (.leaf ⟨214,-82⟩ ⟨1,-3⟩ ⟨1,1⟩ 3)) (.splitX2 (.leaf ⟨214,84⟩ ⟨1,-1⟩ ⟨1,3⟩ 3) (.leaf ⟨218,48⟩ ⟨1,-2⟩ ⟨1,3⟩ 3)))
private theorem c_32 : checkTwoVarTree false (393216) (983040) (131072) (65536) (393216) (-983040) (131072) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree false (393216) (917504) (131072) (131072) (393216) (-983040) (131072) (65536) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 (.leaf ⟨214,-54⟩ ⟨0,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨212,-72⟩ ⟨0,0⟩ ⟨0,1⟩ 2))
private theorem c_34 : checkTwoVarTree false (393216) (917504) (131072) (131072) (327680) (-851968) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨216,72⟩ ⟨0,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨212,72⟩ ⟨0,-1⟩ ⟨0,1⟩ 2)) (.leaf ⟨208,0⟩ ⟨0,-1⟩ ⟨0,1⟩ 3)) (.splitX2 (.splitY3 (.leaf ⟨208,-76⟩ ⟨0,-1⟩ ⟨0,1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨152,-16⟩ ⟨0,-1⟩ ⟨0,1⟩ 2) (.leaf ⟨200,72⟩ ⟨0,0⟩ ⟨0,1⟩ 1))))
private theorem c_35 : checkTwoVarTree false (393216) (917504) (131072) (131072) (458752) (-851968) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree false (393216) (917504) (131072) (131072) (393216) (-851968) (131072) (65536) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY3 t_33 t_36
private theorem c_37 : checkTwoVarTree false (393216) (917504) (131072) (131072) (393216) (-917504) (131072) (131072) t_37 = true := combine_splitY3 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitX2 t_30 t_37
private theorem c_38 : checkTwoVarTree false (262144) (917504) (262144) (131072) (393216) (-917504) (131072) (131072) t_38 = true := combine_splitX2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .splitX3 t_21 t_38
private theorem c_39 : checkTwoVarTree false (262144) (917504) (262144) (131072) (262144) (-917504) (262144) (131072) t_39 = true := combine_splitX3 (by decide) c_21 c_38
private def t_40 : TwoVarTree := .splitY2 t_0 t_39
private theorem c_40 : checkTwoVarTree false (262144) (786432) (262144) (262144) (262144) (-917504) (262144) (131072) t_40 = true := combine_splitY2 (by decide) c_0 c_39
private def t_41 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip))))
private theorem c_41 : checkTwoVarTree false (262144) (786432) (262144) (262144) (262144) (-655360) (262144) (131072) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree false (262144) (786432) (262144) (262144) (262144) (-786432) (262144) (262144) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨212,-90⟩ ⟨-2,-1⟩ ⟨0,0⟩ 2)) (.leaf ⟨214,-52⟩ ⟨-1,-2⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨212,-90⟩ ⟨-2,-1⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 .skip (.leaf ⟨154,-28⟩ ⟨-1,-1⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_43 : checkTwoVarTree false (655360) (589824) (131072) (65536) (131072) (-983040) (131072) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨176,-84⟩ ⟨-1,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨98,16⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨144,0⟩ ⟨1,-2⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨192,-34⟩ ⟨0,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨184,-56⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_44 : checkTwoVarTree false (655360) (720896) (131072) (65536) (131072) (-983040) (131072) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (655360) (655360) (131072) (131072) (131072) (-983040) (131072) (65536) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_46 : checkTwoVarTree false (655360) (655360) (131072) (131072) (131072) (-851968) (131072) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree false (655360) (655360) (131072) (131072) (131072) (-917504) (131072) (131072) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨144,-64⟩ ⟨3,-9⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_48 : checkTwoVarTree false (917504) (655360) (131072) (131072) (131072) (-917504) (131072) (131072) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (786432) (655360) (262144) (131072) (131072) (-917504) (131072) (131072) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨116,36⟩ ⟨0,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨212,48⟩ ⟨-1,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY3 .skip (.leaf ⟨154,12⟩ ⟨-1,0⟩ ⟨0,0⟩ 4))))
private theorem c_50 : checkTwoVarTree false (655360) (589824) (131072) (65536) (393216) (-983040) (131072) (65536) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨212,-48⟩ ⟨-1,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨104,-16⟩ ⟨0,-1⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.leaf ⟨112,-2⟩ ⟨0,-1⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitY2 (.leaf ⟨192,-84⟩ ⟨-1,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨160,-68⟩ ⟨1,-4⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨192,-84⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨88,-42⟩ ⟨0,-1⟩ ⟨0,0⟩ 3))))
private theorem c_51 : checkTwoVarTree false (655360) (720896) (131072) (65536) (393216) (-983040) (131072) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (655360) (655360) (131072) (131072) (393216) (-983040) (131072) (65536) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_53 : checkTwoVarTree false (655360) (655360) (131072) (131072) (327680) (-851968) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨150,62⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY3 (.leaf ⟨200,-84⟩ ⟨-1,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_54 : checkTwoVarTree false (655360) (655360) (131072) (131072) (458752) (-851968) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (655360) (655360) (131072) (131072) (393216) (-851968) (131072) (65536) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_52 t_55
private theorem c_56 : checkTwoVarTree false (655360) (655360) (131072) (131072) (393216) (-917504) (131072) (131072) t_56 = true := combine_splitY3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_57 : checkTwoVarTree false (851968) (589824) (65536) (65536) (393216) (-983040) (131072) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_58 : checkTwoVarTree false (851968) (589824) (65536) (65536) (393216) (-851968) (131072) (65536) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree false (851968) (589824) (65536) (65536) (393216) (-917504) (131072) (131072) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree false (983040) (589824) (65536) (65536) (393216) (-917504) (131072) (131072) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree false (917504) (589824) (131072) (65536) (393216) (-917504) (131072) (131072) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) .skip)) (.splitX3 (.leaf ⟨128,0⟩ ⟨11,-9⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨160,-40⟩ ⟨5,-8⟩ ⟨0,0⟩ 3) .skip) .skip))) .skip)
private theorem c_62 : checkTwoVarTree false (917504) (720896) (131072) (65536) (393216) (-917504) (131072) (131072) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree false (917504) (655360) (131072) (131072) (393216) (-917504) (131072) (131072) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_56 t_63
private theorem c_64 : checkTwoVarTree false (786432) (655360) (262144) (131072) (393216) (-917504) (131072) (131072) t_64 = true := combine_splitX2 (by decide) c_56 c_63
private def t_65 : TwoVarTree := .splitX3 t_49 t_64
private theorem c_65 : checkTwoVarTree false (786432) (655360) (262144) (131072) (262144) (-917504) (262144) (131072) t_65 = true := combine_splitX3 (by decide) c_49 c_64
private def t_66 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨176,0⟩ ⟨13,-9⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) .skip))))
private theorem c_66 : checkTwoVarTree false (786432) (655360) (262144) (131072) (262144) (-655360) (262144) (131072) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree false (786432) (655360) (262144) (131072) (262144) (-786432) (262144) (262144) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨218,-10⟩ ⟨4,-6⟩ ⟨1,1⟩ 7) (.leaf ⟨200,-90⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨180,18⟩ ⟨9,-10⟩ ⟨0,1⟩ 3) (.leaf ⟨146,-20⟩ ⟨3,-5⟩ ⟨0,1⟩ 3)) (.leaf ⟨176,-16⟩ ⟨8,-11⟩ ⟨0,0⟩ 1)) .skip))
private theorem c_68 : checkTwoVarTree false (655360) (851968) (131072) (65536) (65536) (-983040) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨212,-64⟩ ⟨1,-2⟩ ⟨0,1⟩ 3) (.leaf ⟨218,36⟩ ⟨4,-4⟩ ⟨0,1⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_69 : checkTwoVarTree false (655360) (851968) (131072) (65536) (196608) (-983040) (65536) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree false (655360) (851968) (131072) (65536) (131072) (-983040) (131072) (65536) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_71 : checkTwoVarTree false (655360) (851968) (131072) (65536) (131072) (-851968) (131072) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY3 t_70 t_71
private theorem c_72 : checkTwoVarTree false (655360) (851968) (131072) (65536) (131072) (-917504) (131072) (131072) t_72 = true := combine_splitY3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree false (655360) (983040) (131072) (65536) (131072) (-917504) (131072) (131072) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree false (655360) (917504) (131072) (131072) (131072) (-917504) (131072) (131072) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨212,-44⟩ ⟨1,-4⟩ ⟨0,1⟩ 2) (.leaf ⟨150,-32⟩ ⟨1,-2⟩ ⟨0,1⟩ 3)) (.splitY2 (.leaf ⟨200,0⟩ ⟨1,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨212,-72⟩ ⟨1,-2⟩ ⟨1,1⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 7) (.splitY2 (.leaf ⟨160,-56⟩ ⟨1,-3⟩ ⟨0,0⟩ 4) .skip))) .skip)
private theorem c_75 : checkTwoVarTree false (655360) (917504) (131072) (131072) (393216) (-983040) (131072) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨176,0⟩ ⟨10,-11⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.splitX2 (.leaf ⟨184,72⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitY3 (.leaf ⟨184,72⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨176,8⟩ ⟨10,-11⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_76 : checkTwoVarTree false (655360) (917504) (131072) (131072) (393216) (-851968) (131072) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree false (655360) (917504) (131072) (131072) (393216) (-917504) (131072) (131072) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX3 t_74 t_77
private theorem c_78 : checkTwoVarTree false (655360) (917504) (131072) (131072) (262144) (-917504) (262144) (131072) t_78 = true := combine_splitX3 (by decide) c_74 c_77
private def t_79 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) .skip))
private theorem c_79 : checkTwoVarTree false (655360) (917504) (131072) (131072) (262144) (-655360) (262144) (131072) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree false (655360) (917504) (131072) (131072) (262144) (-786432) (262144) (262144) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree false (917504) (917504) (131072) (131072) (262144) (-786432) (262144) (262144) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree false (786432) (917504) (262144) (131072) (262144) (-786432) (262144) (262144) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_67 t_82
private theorem c_83 : checkTwoVarTree false (786432) (786432) (262144) (262144) (262144) (-786432) (262144) (262144) t_83 = true := combine_splitY2 (by decide) c_67 c_82
private def t_84 : TwoVarTree := .splitX2 t_42 t_83
private theorem c_84 : checkTwoVarTree false (524288) (786432) (524288) (262144) (262144) (-786432) (262144) (262144) t_84 = true := combine_splitX2 (by decide) c_42 c_83

def s2_tree_117 : TwoVarTree := t_84
theorem s2_cert_117 : checkTwoVarTree false (524288) (786432) (524288) (262144) (262144) (-786432) (262144) (262144) s2_tree_117 = true := c_84

end DualSmale
