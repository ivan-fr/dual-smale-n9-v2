import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨176,-60⟩ ⟨0,-1⟩ ⟨0,0⟩ 5)) .skip)))))
private theorem c_0 : checkTwoVarTree false (262144) (655360) (262144) (131072) (655360) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.splitY3 .skip (.leaf ⟨218,90⟩ ⟨0,-1⟩ ⟨0,0⟩ 4))) .skip) (.splitX2 (.splitX3 (.splitY2 (.splitY3 .skip (.leaf ⟨214,22⟩ ⟨0,-1⟩ ⟨0,0⟩ 4)) (.leaf ⟨218,10⟩ ⟨1,-1⟩ ⟨4,6⟩ 7)) (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨180,-18⟩ ⟨0,-1⟩ ⟨9,10⟩ 3) (.leaf ⟨146,20⟩ ⟨0,-1⟩ ⟨3,5⟩ 3))))) (.splitX3 (.splitY3 (.leaf ⟨218,-36⟩ ⟨0,-1⟩ ⟨4,4⟩ 3) (.leaf ⟨212,64⟩ ⟨0,-1⟩ ⟨1,2⟩ 3)) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 4))))))
private theorem c_1 : checkTwoVarTree false (131072) (917504) (131072) (131072) (655360) (-917504) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨212,72⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨184,-72⟩ ⟨0,-1⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.leaf ⟨184,-72⟩ ⟨0,-1⟩ ⟨0,0⟩ 3)))))
private theorem c_2 : checkTwoVarTree false (393216) (851968) (131072) (65536) (655360) (-917504) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨150,32⟩ ⟨0,-1⟩ ⟨1,2⟩ 3) (.leaf ⟨212,44⟩ ⟨0,-1⟩ ⟨1,4⟩ 2)) (.splitY3 (.leaf ⟨212,72⟩ ⟨1,-1⟩ ⟨1,2⟩ 3) (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨1,2⟩ 3))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 7) (.splitY3 .skip (.leaf ⟨160,56⟩ ⟨0,0⟩ ⟨1,3⟩ 4)))))
private theorem c_3 : checkTwoVarTree false (393216) (983040) (131072) (65536) (655360) (-917504) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (393216) (917504) (131072) (131072) (655360) (-917504) (131072) (131072) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree false (262144) (917504) (262144) (131072) (655360) (-917504) (131072) (131072) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree false (262144) (786432) (262144) (262144) (655360) (-917504) (131072) (131072) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree false (262144) (786432) (262144) (262144) (917504) (-917504) (131072) (131072) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree false (262144) (786432) (262144) (262144) (786432) (-917504) (262144) (131072) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.leaf ⟨184,-84⟩ ⟨0,0⟩ ⟨3,1⟩ 2))))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨204,-36⟩ ⟨0,0⟩ ⟨3,2⟩ 3))))))
private theorem c_9 : checkTwoVarTree false (262144) (655360) (262144) (131072) (655360) (-655360) (131072) (131072) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨204,84⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨204,52⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,-1⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨212,72⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨176,64⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))))
private theorem c_10 : checkTwoVarTree false (131072) (917504) (131072) (131072) (655360) (-720896) (131072) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨212,70⟩ ⟨0,0⟩ ⟨0,1⟩ 4)))
private theorem c_11 : checkTwoVarTree false (131072) (917504) (131072) (131072) (655360) (-589824) (131072) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (131072) (917504) (131072) (131072) (655360) (-655360) (131072) (131072) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY2 (.leaf ⟨204,52⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitX2 (.leaf ⟨112,36⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨200,86⟩ ⟨0,0⟩ ⟨-1,2⟩ 3)))
private theorem c_13 : checkTwoVarTree false (393216) (917504) (131072) (131072) (589824) (-720896) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨212,-48⟩ ⟨0,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY3 (.leaf ⟨160,68⟩ ⟨0,0⟩ ⟨1,4⟩ 3) (.leaf ⟨192,84⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.splitY3 (.leaf ⟨184,-8⟩ ⟨0,0⟩ ⟨2,3⟩ 4) (.leaf ⟨192,84⟩ ⟨0,0⟩ ⟨-1,1⟩ 3))))
private theorem c_14 : checkTwoVarTree false (393216) (917504) (131072) (131072) (720896) (-720896) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree false (393216) (917504) (131072) (131072) (655360) (-720896) (131072) (65536) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨204,-8⟩ ⟨0,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨212,76⟩ ⟨2,-1⟩ ⟨0,0⟩ 3))))
private theorem c_16 : checkTwoVarTree false (393216) (917504) (131072) (131072) (655360) (-589824) (131072) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree false (393216) (917504) (131072) (131072) (655360) (-655360) (131072) (131072) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_12 t_17
private theorem c_18 : checkTwoVarTree false (262144) (917504) (262144) (131072) (655360) (-655360) (131072) (131072) t_18 = true := combine_splitX2 (by decide) c_12 c_17
private def t_19 : TwoVarTree := .splitY2 t_9 t_18
private theorem c_19 : checkTwoVarTree false (262144) (786432) (262144) (262144) (655360) (-655360) (131072) (131072) t_19 = true := combine_splitY2 (by decide) c_9 c_18
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))) .skip)))
private theorem c_20 : checkTwoVarTree false (262144) (655360) (262144) (131072) (917504) (-655360) (131072) (131072) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨144,64⟩ ⟨0,0⟩ ⟨3,9⟩ 2) .skip)) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)))) .skip) (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨124,28⟩ ⟨0,0⟩ ⟨3,3⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) .skip))
private theorem c_21 : checkTwoVarTree false (131072) (917504) (131072) (131072) (917504) (-655360) (131072) (131072) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨160,40⟩ ⟨0,0⟩ ⟨5,8⟩ 3) .skip))) (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)))) .skip)
private theorem c_22 : checkTwoVarTree false (393216) (917504) (131072) (131072) (917504) (-720896) (131072) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_23 : checkTwoVarTree false (393216) (851968) (131072) (65536) (851968) (-589824) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨56,16⟩ ⟨0,0⟩ ⟨2,3⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨184,32⟩ ⟨0,0⟩ ⟨6,9⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_24 : checkTwoVarTree false (393216) (983040) (131072) (65536) (851968) (-589824) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (393216) (917504) (131072) (131072) (851968) (-589824) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree false (393216) (917504) (131072) (131072) (983040) (-589824) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (393216) (917504) (131072) (131072) (917504) (-589824) (131072) (65536) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitY3 t_22 t_27
private theorem c_28 : checkTwoVarTree false (393216) (917504) (131072) (131072) (917504) (-655360) (131072) (131072) t_28 = true := combine_splitY3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := .splitX2 t_21 t_28
private theorem c_29 : checkTwoVarTree false (262144) (917504) (262144) (131072) (917504) (-655360) (131072) (131072) t_29 = true := combine_splitX2 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitY2 t_20 t_29
private theorem c_30 : checkTwoVarTree false (262144) (786432) (262144) (262144) (917504) (-655360) (131072) (131072) t_30 = true := combine_splitY2 (by decide) c_20 c_29
private def t_31 : TwoVarTree := .splitX3 t_19 t_30
private theorem c_31 : checkTwoVarTree false (262144) (786432) (262144) (262144) (786432) (-655360) (262144) (131072) t_31 = true := combine_splitX3 (by decide) c_19 c_30
private def t_32 : TwoVarTree := .splitY3 t_8 t_31
private theorem c_32 : checkTwoVarTree false (262144) (786432) (262144) (262144) (786432) (-786432) (262144) (262144) t_32 = true := combine_splitY3 (by decide) c_8 c_31
private def t_33 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨204,-24⟩ ⟨0,0⟩ ⟨2,3⟩ 4) (.leaf ⟨200,-72⟩ ⟨0,0⟩ ⟨4,3⟩ 3))) (.splitX2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨184,56⟩ ⟨0,0⟩ ⟨3,7⟩ 2) .skip)))))
private theorem c_33 : checkTwoVarTree false (655360) (589824) (131072) (65536) (655360) (-917504) (131072) (131072) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨184,8⟩ ⟨1,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨204,-52⟩ ⟨0,0⟩ ⟨1,1⟩ 3)) (.splitY3 .skip (.leaf ⟨184,56⟩ ⟨0,0⟩ ⟨3,7⟩ 4)))) (.splitY3 .skip (.splitX3 (.splitY3 (.leaf ⟨200,-52⟩ ⟨0,0⟩ ⟨4,3⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 .skip (.splitX3 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨7,7⟩ 3) .skip)))))
private theorem c_34 : checkTwoVarTree false (655360) (720896) (131072) (65536) (655360) (-917504) (131072) (131072) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (655360) (655360) (131072) (131072) (655360) (-917504) (131072) (131072) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX2 (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))) .skip)) (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨160,-32⟩ ⟨5,-6⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) .skip))) .skip))
private theorem c_36 : checkTwoVarTree false (917504) (655360) (131072) (131072) (655360) (-917504) (131072) (131072) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (786432) (655360) (262144) (131072) (655360) (-917504) (131072) (131072) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.splitY3 (.leaf ⟨176,-48⟩ ⟨1,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨204,-60⟩ ⟨1,-2⟩ ⟨0,0⟩ 4)) (.splitY3 .skip (.leaf ⟨184,56⟩ ⟨0,0⟩ ⟨3,7⟩ 4)))) (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨184,-56⟩ ⟨3,-7⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.splitY3 .skip (.leaf ⟨184,56⟩ ⟨0,0⟩ ⟨3,7⟩ 4)) .skip)))) .skip) .skip)
private theorem c_38 : checkTwoVarTree false (786432) (917504) (262144) (131072) (655360) (-917504) (131072) (131072) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (786432) (786432) (262144) (262144) (655360) (-917504) (131072) (131072) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree false (786432) (786432) (262144) (262144) (917504) (-917504) (131072) (131072) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree false (786432) (786432) (262144) (262144) (786432) (-917504) (262144) (131072) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨200,56⟩ ⟨0,0⟩ ⟨1,2⟩ 2) (.leaf ⟨204,36⟩ ⟨3,-2⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_42 : checkTwoVarTree false (655360) (655360) (131072) (131072) (589824) (-720896) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨184,-84⟩ ⟨0,0⟩ ⟨3,1⟩ 7)))
private theorem c_43 : checkTwoVarTree false (655360) (589824) (131072) (65536) (720896) (-720896) (65536) (65536) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨168,56⟩ ⟨0,0⟩ ⟨4,7⟩ 2)) (.leaf ⟨176,-84⟩ ⟨0,0⟩ ⟨3,1⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨184,56⟩ ⟨0,0⟩ ⟨4,7⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_44 : checkTwoVarTree false (655360) (720896) (131072) (65536) (720896) (-720896) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree false (655360) (655360) (131072) (131072) (720896) (-720896) (65536) (65536) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX3 t_42 t_45
private theorem c_46 : checkTwoVarTree false (655360) (655360) (131072) (131072) (655360) (-720896) (131072) (65536) t_46 = true := combine_splitX3 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_47 : checkTwoVarTree false (655360) (655360) (131072) (131072) (589824) (-589824) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨204,-8⟩ ⟨0,0⟩ ⟨3,2⟩ 4) (.splitY3 (.leaf ⟨204,-24⟩ ⟨0,0⟩ ⟨3,2⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨204,-36⟩ ⟨0,0⟩ ⟨3,2⟩ 5) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_48 : checkTwoVarTree false (655360) (655360) (131072) (131072) (720896) (-589824) (65536) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree false (655360) (655360) (131072) (131072) (655360) (-589824) (131072) (65536) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY3 t_46 t_49
private theorem c_50 : checkTwoVarTree false (655360) (655360) (131072) (131072) (655360) (-655360) (131072) (131072) t_50 = true := combine_splitY3 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_51 : checkTwoVarTree false (851968) (589824) (65536) (65536) (589824) (-720896) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_52 : checkTwoVarTree false (851968) (589824) (65536) (65536) (720896) (-720896) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (851968) (589824) (65536) (65536) (655360) (-720896) (131072) (65536) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_54 : checkTwoVarTree false (851968) (589824) (65536) (65536) (655360) (-589824) (131072) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree false (851968) (589824) (65536) (65536) (655360) (-655360) (131072) (131072) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree false (983040) (589824) (65536) (65536) (655360) (-655360) (131072) (131072) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree false (917504) (589824) (131072) (65536) (655360) (-655360) (131072) (131072) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨60,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 5) .skip) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨128,-24⟩ ⟨5,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) .skip)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 3) .skip) .skip))) .skip)
private theorem c_58 : checkTwoVarTree false (917504) (720896) (131072) (65536) (655360) (-655360) (131072) (131072) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree false (917504) (655360) (131072) (131072) (655360) (-655360) (131072) (131072) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_50 t_59
private theorem c_60 : checkTwoVarTree false (786432) (655360) (262144) (131072) (655360) (-655360) (131072) (131072) t_60 = true := combine_splitX2 (by decide) c_50 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip))) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,24⟩ ⟨0,0⟩ ⟨5,6⟩ 3)) .skip)))) .skip)
private theorem c_61 : checkTwoVarTree false (655360) (655360) (131072) (131072) (917504) (-720896) (131072) (65536) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨12,9⟩ 4) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))))
private theorem c_62 : checkTwoVarTree false (655360) (589824) (131072) (65536) (851968) (-589824) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_63 : checkTwoVarTree false (589824) (720896) (65536) (65536) (851968) (-589824) (65536) (65536) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,9⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_64 : checkTwoVarTree false (720896) (720896) (65536) (65536) (851968) (-589824) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (655360) (720896) (131072) (65536) (851968) (-589824) (65536) (65536) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_62 t_65
private theorem c_66 : checkTwoVarTree false (655360) (655360) (131072) (131072) (851968) (-589824) (65536) (65536) t_66 = true := combine_splitY2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := .skip
private theorem c_67 : checkTwoVarTree false (655360) (655360) (131072) (131072) (983040) (-589824) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree false (655360) (655360) (131072) (131072) (917504) (-589824) (131072) (65536) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_61 t_68
private theorem c_69 : checkTwoVarTree false (655360) (655360) (131072) (131072) (917504) (-655360) (131072) (131072) t_69 = true := combine_splitY3 (by decide) c_61 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,5⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,5⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨12,-9⟩ ⟨0,0⟩ 3))) .skip)) .skip) .skip) (.splitX3 (.splitX2 (.splitY3 .skip (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) .skip)) .skip) .skip))
private theorem c_70 : checkTwoVarTree false (917504) (655360) (131072) (131072) (917504) (-720896) (131072) (65536) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_71 : checkTwoVarTree false (851968) (589824) (65536) (65536) (851968) (-622592) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_72 : checkTwoVarTree false (851968) (589824) (65536) (65536) (851968) (-557056) (65536) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (851968) (589824) (65536) (65536) (851968) (-589824) (65536) (65536) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .skip
private theorem c_74 : checkTwoVarTree false (983040) (589824) (65536) (65536) (851968) (-589824) (65536) (65536) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (917504) (589824) (131072) (65536) (851968) (-589824) (65536) (65536) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,9⟩ 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 4))) .skip) .skip) .skip)
private theorem c_76 : checkTwoVarTree false (917504) (720896) (131072) (65536) (851968) (-589824) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree false (917504) (655360) (131072) (131072) (851968) (-589824) (65536) (65536) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .skip
private theorem c_78 : checkTwoVarTree false (917504) (655360) (131072) (131072) (983040) (-589824) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX3 t_77 t_78
private theorem c_79 : checkTwoVarTree false (917504) (655360) (131072) (131072) (917504) (-589824) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY3 t_70 t_79
private theorem c_80 : checkTwoVarTree false (917504) (655360) (131072) (131072) (917504) (-655360) (131072) (131072) t_80 = true := combine_splitY3 (by decide) c_70 c_79
private def t_81 : TwoVarTree := .splitX2 t_69 t_80
private theorem c_81 : checkTwoVarTree false (786432) (655360) (262144) (131072) (917504) (-655360) (131072) (131072) t_81 = true := combine_splitX2 (by decide) c_69 c_80
private def t_82 : TwoVarTree := .splitX3 t_60 t_81
private theorem c_82 : checkTwoVarTree false (786432) (655360) (262144) (131072) (786432) (-655360) (262144) (131072) t_82 = true := combine_splitX3 (by decide) c_60 c_81
private def t_83 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨200,52⟩ ⟨4,-3⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨184,40⟩ ⟨0,0⟩ ⟨4,7⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨200,4⟩ ⟨7,-7⟩ ⟨0,0⟩ 3) .skip) .skip)))
private theorem c_83 : checkTwoVarTree false (655360) (851968) (131072) (65536) (655360) (-720896) (131072) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨200,52⟩ ⟨4,-3⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨168,-56⟩ ⟨3,-7⟩ ⟨0,0⟩ 2) .skip) .skip)))
private theorem c_84 : checkTwoVarTree false (655360) (851968) (131072) (65536) (655360) (-589824) (131072) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree false (655360) (851968) (131072) (65536) (655360) (-655360) (131072) (131072) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .skip
private theorem c_86 : checkTwoVarTree false (655360) (983040) (131072) (65536) (655360) (-655360) (131072) (131072) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (655360) (917504) (131072) (131072) (655360) (-655360) (131072) (131072) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨160,32⟩ ⟨0,0⟩ ⟨5,6⟩ 3) .skip)) (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip))) .skip) .skip) (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) .skip)) .skip) .skip))
private theorem c_88 : checkTwoVarTree false (655360) (917504) (131072) (131072) (917504) (-655360) (131072) (131072) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree false (655360) (917504) (131072) (131072) (786432) (-655360) (262144) (131072) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree false (917504) (917504) (131072) (131072) (786432) (-655360) (262144) (131072) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree false (786432) (917504) (262144) (131072) (786432) (-655360) (262144) (131072) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_82 t_91
private theorem c_92 : checkTwoVarTree false (786432) (786432) (262144) (262144) (786432) (-655360) (262144) (131072) t_92 = true := combine_splitY2 (by decide) c_82 c_91
private def t_93 : TwoVarTree := .splitY3 t_41 t_92
private theorem c_93 : checkTwoVarTree false (786432) (786432) (262144) (262144) (786432) (-786432) (262144) (262144) t_93 = true := combine_splitY3 (by decide) c_41 c_92
private def t_94 : TwoVarTree := .splitX2 t_32 t_93
private theorem c_94 : checkTwoVarTree false (524288) (786432) (524288) (262144) (786432) (-786432) (262144) (262144) t_94 = true := combine_splitX2 (by decide) c_32 c_93

def s2_tree_118 : TwoVarTree := t_94
theorem s2_cert_118 : checkTwoVarTree false (524288) (786432) (524288) (262144) (786432) (-786432) (262144) (262144) s2_tree_118 = true := c_94

end DualSmale
