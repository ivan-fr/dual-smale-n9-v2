import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (262144) (262144) (262144) (262144) (-786432) (-786432) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-917504) (-917504) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨144,-56⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.leaf ⟨192,-66⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))))
private theorem c_2 : checkTwoVarTree false (786432) (131072) (262144) (131072) (-655360) (-917504) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))))
private theorem c_3 : checkTwoVarTree false (786432) (393216) (262144) (131072) (-655360) (-917504) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-655360) (-917504) (131072) (131072) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-786432) (-917504) (262144) (131072) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨204,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitY2 (.leaf ⟨204,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2)))))
private theorem c_6 : checkTwoVarTree false (786432) (131072) (262144) (131072) (-917504) (-655360) (131072) (131072) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))) (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) (.splitX3 .skip (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))))
private theorem c_7 : checkTwoVarTree false (786432) (393216) (262144) (131072) (-917504) (-655360) (131072) (131072) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-917504) (-655360) (131072) (131072) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨204,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_9 : checkTwoVarTree false (786432) (131072) (262144) (131072) (-655360) (-655360) (131072) (131072) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_10 : checkTwoVarTree false (655360) (393216) (131072) (131072) (-655360) (-655360) (131072) (131072) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_11 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-655360) (-655360) (131072) (131072) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (786432) (393216) (262144) (131072) (-655360) (-655360) (131072) (131072) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-655360) (-655360) (131072) (131072) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX3 t_8 t_13
private theorem c_14 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-786432) (-655360) (262144) (131072) t_14 = true := combine_splitX3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_5 t_14
private theorem c_15 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-786432) (-786432) (262144) (262144) t_15 = true := combine_splitY3 (by decide) c_5 c_14
private def t_16 : TwoVarTree := .splitX2 t_0 t_15
private theorem c_16 : checkTwoVarTree false (524288) (262144) (524288) (262144) (-786432) (-786432) (262144) (262144) t_16 = true := combine_splitX2 (by decide) c_0 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree false (262144) (262144) (262144) (262144) (-262144) (-786432) (262144) (262144) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip .skip) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 .skip .skip) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 7))) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2)))))
private theorem c_18 : checkTwoVarTree false (786432) (131072) (262144) (131072) (-393216) (-917504) (131072) (131072) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_19 : checkTwoVarTree false (655360) (393216) (131072) (131072) (-393216) (-917504) (131072) (131072) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_20 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-393216) (-983040) (131072) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_21 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-393216) (-851968) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-393216) (-917504) (131072) (131072) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_19 t_22
private theorem c_23 : checkTwoVarTree false (786432) (393216) (262144) (131072) (-393216) (-917504) (131072) (131072) t_23 = true := combine_splitX2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY2 t_18 t_23
private theorem c_24 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-393216) (-917504) (131072) (131072) t_24 = true := combine_splitY2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree false (655360) (131072) (131072) (131072) (-131072) (-917504) (131072) (131072) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨204,-24⟩ ⟨1,0⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3))))
private theorem c_26 : checkTwoVarTree false (917504) (131072) (131072) (131072) (-131072) (-983040) (131072) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_27 : checkTwoVarTree false (917504) (131072) (131072) (131072) (-131072) (-851968) (131072) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (917504) (131072) (131072) (131072) (-131072) (-917504) (131072) (131072) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree false (786432) (131072) (262144) (131072) (-131072) (-917504) (131072) (131072) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨200,84⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_30 : checkTwoVarTree false (655360) (393216) (131072) (131072) (-131072) (-917504) (131072) (131072) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_31 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-196608) (-983040) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨208,68⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨176,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_32 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-65536) (-983040) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-131072) (-983040) (131072) (65536) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_34 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-131072) (-851968) (131072) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-131072) (-917504) (131072) (131072) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_30 t_35
private theorem c_36 : checkTwoVarTree false (786432) (393216) (262144) (131072) (-131072) (-917504) (131072) (131072) t_36 = true := combine_splitX2 (by decide) c_30 c_35
private def t_37 : TwoVarTree := .splitY2 t_29 t_36
private theorem c_37 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-131072) (-917504) (131072) (131072) t_37 = true := combine_splitY2 (by decide) c_29 c_36
private def t_38 : TwoVarTree := .splitX3 t_24 t_37
private theorem c_38 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-262144) (-917504) (262144) (131072) t_38 = true := combine_splitX3 (by decide) c_24 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip))) .skip)
private theorem c_39 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-262144) (-655360) (262144) (131072) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-262144) (-786432) (262144) (262144) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX2 t_17 t_40
private theorem c_41 : checkTwoVarTree false (524288) (262144) (524288) (262144) (-262144) (-786432) (262144) (262144) t_41 = true := combine_splitX2 (by decide) c_17 c_40
private def t_42 : TwoVarTree := .splitX3 t_16 t_41
private theorem c_42 : checkTwoVarTree false (524288) (262144) (524288) (262144) (-524288) (-786432) (524288) (262144) t_42 = true := combine_splitX3 (by decide) c_16 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree false (262144) (262144) (262144) (262144) (-786432) (-262144) (262144) (262144) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨204,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_44 : checkTwoVarTree false (786432) (131072) (262144) (131072) (-917504) (-393216) (131072) (131072) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_45 : checkTwoVarTree false (655360) (393216) (131072) (131072) (-917504) (-393216) (131072) (131072) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_46 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-458752) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_47 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-851968) (-458752) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-917504) (-458752) (131072) (65536) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_49 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-360448) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_50 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-294912) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-327680) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_52 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-851968) (-327680) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-917504) (-327680) (131072) (65536) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitY3 t_48 t_53
private theorem c_54 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-917504) (-393216) (131072) (131072) t_54 = true := combine_splitY3 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .splitX2 t_45 t_54
private theorem c_55 : checkTwoVarTree false (786432) (393216) (262144) (131072) (-917504) (-393216) (131072) (131072) t_55 = true := combine_splitX2 (by decide) c_45 c_54
private def t_56 : TwoVarTree := .splitY2 t_44 t_55
private theorem c_56 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-917504) (-393216) (131072) (131072) t_56 = true := combine_splitY2 (by decide) c_44 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_57 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-655360) (-393216) (131072) (131072) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-786432) (-393216) (262144) (131072) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree false (786432) (131072) (262144) (131072) (-917504) (-196608) (131072) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_60 : checkTwoVarTree false (655360) (393216) (131072) (131072) (-917504) (-196608) (131072) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))))
private theorem c_61 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-229376) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 7)) (.leaf ⟨32,0⟩ ⟨3,-2⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.splitY3 (.leafQ3 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))))
private theorem c_62 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-163840) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-196608) (65536) (65536) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_64 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-851968) (-196608) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-917504) (-196608) (131072) (65536) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX2 t_60 t_65
private theorem c_66 : checkTwoVarTree false (786432) (393216) (262144) (131072) (-917504) (-196608) (131072) (65536) t_66 = true := combine_splitX2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := .splitY2 t_59 t_66
private theorem c_67 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-917504) (-196608) (131072) (65536) t_67 = true := combine_splitY2 (by decide) c_59 c_66
private def t_68 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_68 : checkTwoVarTree false (786432) (131072) (262144) (131072) (-917504) (-65536) (131072) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_69 : checkTwoVarTree false (655360) (393216) (131072) (131072) (-917504) (-65536) (131072) (65536) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_70 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-98304) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)
private theorem c_71 : checkTwoVarTree false (917504) (327680) (131072) (65536) (-983040) (-32768) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leafQ3 3) (.leaf ⟨126,71⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨45,29⟩ ⟨64,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨48,2⟩ ⟨51,-41⟩ ⟨0,0⟩ 4)))))
private theorem c_72 : checkTwoVarTree false (851968) (458752) (65536) (65536) (-1015808) (-32768) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 2)
private theorem c_73 : checkTwoVarTree false (851968) (458752) (65536) (65536) (-950272) (-32768) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree false (851968) (458752) (65536) (65536) (-983040) (-32768) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨9,4⟩ ⟨4,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨107,-71⟩ ⟨0,0⟩ 2) .skip))
private theorem c_75 : checkTwoVarTree false (983040) (458752) (65536) (65536) (-983040) (-32768) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree false (917504) (458752) (131072) (65536) (-983040) (-32768) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY2 t_71 t_76
private theorem c_77 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-32768) (65536) (32768) t_77 = true := combine_splitY2 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY3 t_70 t_77
private theorem c_78 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-983040) (-65536) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_70 c_77
private def t_79 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_79 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-851968) (-65536) (65536) (65536) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree false (917504) (393216) (131072) (131072) (-917504) (-65536) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX2 t_69 t_80
private theorem c_81 : checkTwoVarTree false (786432) (393216) (262144) (131072) (-917504) (-65536) (131072) (65536) t_81 = true := combine_splitX2 (by decide) c_69 c_80
private def t_82 : TwoVarTree := .splitY2 t_68 t_81
private theorem c_82 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-917504) (-65536) (131072) (65536) t_82 = true := combine_splitY2 (by decide) c_68 c_81
private def t_83 : TwoVarTree := .splitY3 t_67 t_82
private theorem c_83 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-917504) (-131072) (131072) (131072) t_83 = true := combine_splitY3 (by decide) c_67 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-655360) (-131072) (131072) (131072) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-786432) (-131072) (262144) (131072) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY3 t_58 t_85
private theorem c_86 : checkTwoVarTree false (786432) (262144) (262144) (262144) (-786432) (-262144) (262144) (262144) t_86 = true := combine_splitY3 (by decide) c_58 c_85
private def t_87 : TwoVarTree := .splitX2 t_43 t_86
private theorem c_87 : checkTwoVarTree false (524288) (262144) (524288) (262144) (-786432) (-262144) (262144) (262144) t_87 = true := combine_splitX2 (by decide) c_43 c_86
private def t_88 : TwoVarTree := .skip
private theorem c_88 : checkTwoVarTree false (524288) (262144) (524288) (262144) (-262144) (-262144) (262144) (262144) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree false (524288) (262144) (524288) (262144) (-524288) (-262144) (524288) (262144) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY3 t_42 t_89
private theorem c_90 : checkTwoVarTree false (524288) (262144) (524288) (262144) (-524288) (-524288) (524288) (524288) t_90 = true := combine_splitY3 (by decide) c_42 c_89

def s2_tree_75 : TwoVarTree := t_90
theorem s2_cert_75 : checkTwoVarTree false (524288) (262144) (524288) (262144) (-524288) (-524288) (524288) (524288) s2_tree_75 = true := c_90

end DualSmale
