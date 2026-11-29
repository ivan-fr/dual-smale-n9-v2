import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (262144) (262144) (262144) (262144) (262144) (-786432) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (655360) (131072) (131072) (131072) (131072) (-917504) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 5) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))
private theorem c_2 : checkTwoVarTree false (917504) (131072) (131072) (131072) (131072) (-983040) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2)))
private theorem c_3 : checkTwoVarTree false (917504) (131072) (131072) (131072) (131072) (-851968) (131072) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree false (917504) (131072) (131072) (131072) (131072) (-917504) (131072) (131072) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree false (786432) (131072) (262144) (131072) (131072) (-917504) (131072) (131072) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))) (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_6 : checkTwoVarTree false (655360) (393216) (131072) (131072) (131072) (-917504) (131072) (131072) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨208,68⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨204,16⟩ ⟨2,-1⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_7 : checkTwoVarTree false (917504) (393216) (131072) (131072) (65536) (-983040) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨208,60⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨204,44⟩ ⟨2,-1⟩ ⟨0,0⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨120,0⟩ ⟨13,-7⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_8 : checkTwoVarTree false (917504) (393216) (131072) (131072) (196608) (-983040) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (917504) (393216) (131072) (131072) (131072) (-983040) (131072) (65536) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨112,-8⟩ ⟨130,-83⟩ ⟨0,0⟩ 4) .skip)))))
private theorem c_10 : checkTwoVarTree false (917504) (393216) (131072) (131072) (131072) (-851968) (131072) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree false (917504) (393216) (131072) (131072) (131072) (-917504) (131072) (131072) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_6 t_11
private theorem c_12 : checkTwoVarTree false (786432) (393216) (262144) (131072) (131072) (-917504) (131072) (131072) t_12 = true := combine_splitX2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitY2 t_5 t_12
private theorem c_13 : checkTwoVarTree false (786432) (262144) (262144) (262144) (131072) (-917504) (131072) (131072) t_13 = true := combine_splitY2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree false (655360) (131072) (131072) (131072) (393216) (-917504) (131072) (131072) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitY3 .skip (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3))))))
private theorem c_15 : checkTwoVarTree false (917504) (131072) (131072) (131072) (393216) (-983040) (131072) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨204,-40⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2)))
private theorem c_16 : checkTwoVarTree false (917504) (131072) (131072) (131072) (327680) (-851968) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY3 (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2))))
private theorem c_17 : checkTwoVarTree false (917504) (131072) (131072) (131072) (458752) (-851968) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (917504) (131072) (131072) (131072) (393216) (-851968) (131072) (65536) t_18 = true := combine_splitX3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_15 t_18
private theorem c_19 : checkTwoVarTree false (917504) (131072) (131072) (131072) (393216) (-917504) (131072) (131072) t_19 = true := combine_splitY3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitX2 t_14 t_19
private theorem c_20 : checkTwoVarTree false (786432) (131072) (262144) (131072) (393216) (-917504) (131072) (131072) t_20 = true := combine_splitX2 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 .skip (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 .skip (.splitY3 (.leaf ⟨140,76⟩ ⟨0,0⟩ ⟨1,3⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))))
private theorem c_21 : checkTwoVarTree false (655360) (393216) (131072) (131072) (393216) (-917504) (131072) (131072) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY3 .skip (.leaf ⟨208,68⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_22 : checkTwoVarTree false (917504) (327680) (131072) (65536) (327680) (-983040) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨212,76⟩ ⟨0,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨204,44⟩ ⟨2,-1⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨136,0⟩ ⟨13,-7⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_23 : checkTwoVarTree false (917504) (458752) (131072) (65536) (327680) (-983040) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (917504) (393216) (131072) (131072) (327680) (-983040) (65536) (65536) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨208,68⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_25 : checkTwoVarTree false (917504) (393216) (131072) (131072) (458752) (-983040) (65536) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree false (917504) (393216) (131072) (131072) (393216) (-983040) (131072) (65536) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨176,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_27 : checkTwoVarTree false (917504) (393216) (131072) (131072) (327680) (-851968) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_28 : checkTwoVarTree false (917504) (327680) (131072) (65536) (458752) (-851968) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨13,-7⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_29 : checkTwoVarTree false (917504) (458752) (131072) (65536) (458752) (-851968) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree false (917504) (393216) (131072) (131072) (458752) (-851968) (65536) (65536) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX3 t_27 t_30
private theorem c_31 : checkTwoVarTree false (917504) (393216) (131072) (131072) (393216) (-851968) (131072) (65536) t_31 = true := combine_splitX3 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitY3 t_26 t_31
private theorem c_32 : checkTwoVarTree false (917504) (393216) (131072) (131072) (393216) (-917504) (131072) (131072) t_32 = true := combine_splitY3 (by decide) c_26 c_31
private def t_33 : TwoVarTree := .splitX2 t_21 t_32
private theorem c_33 : checkTwoVarTree false (786432) (393216) (262144) (131072) (393216) (-917504) (131072) (131072) t_33 = true := combine_splitX2 (by decide) c_21 c_32
private def t_34 : TwoVarTree := .splitY2 t_20 t_33
private theorem c_34 : checkTwoVarTree false (786432) (262144) (262144) (262144) (393216) (-917504) (131072) (131072) t_34 = true := combine_splitY2 (by decide) c_20 c_33
private def t_35 : TwoVarTree := .splitX3 t_13 t_34
private theorem c_35 : checkTwoVarTree false (786432) (262144) (262144) (262144) (262144) (-917504) (262144) (131072) t_35 = true := combine_splitX3 (by decide) c_13 c_34
private def t_36 : TwoVarTree := .skip
private theorem c_36 : checkTwoVarTree false (786432) (262144) (262144) (262144) (131072) (-655360) (131072) (131072) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_37 : checkTwoVarTree false (786432) (131072) (262144) (131072) (393216) (-655360) (131072) (131072) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨114,-59⟩ ⟨0,0⟩ 2) .skip))))) .skip))
private theorem c_38 : checkTwoVarTree false (786432) (393216) (262144) (131072) (393216) (-655360) (131072) (131072) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (786432) (262144) (262144) (262144) (393216) (-655360) (131072) (131072) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_36 t_39
private theorem c_40 : checkTwoVarTree false (786432) (262144) (262144) (262144) (262144) (-655360) (262144) (131072) t_40 = true := combine_splitX3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY3 t_35 t_40
private theorem c_41 : checkTwoVarTree false (786432) (262144) (262144) (262144) (262144) (-786432) (262144) (262144) t_41 = true := combine_splitY3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitX2 t_0 t_41
private theorem c_42 : checkTwoVarTree false (524288) (262144) (524288) (262144) (262144) (-786432) (262144) (262144) t_42 = true := combine_splitX2 (by decide) c_0 c_41
private def t_43 : TwoVarTree := .skip
private theorem c_43 : checkTwoVarTree false (262144) (262144) (262144) (262144) (786432) (-786432) (262144) (262144) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitX2 .skip .skip))) (.splitX3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.leaf ⟨184,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)))))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 .skip .skip)) .skip)))))))
private theorem c_44 : checkTwoVarTree false (786432) (131072) (262144) (131072) (655360) (-917504) (131072) (131072) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.leaf ⟨200,-60⟩ ⟨0,0⟩ ⟨4,3⟩ 4)))) .skip))
private theorem c_45 : checkTwoVarTree false (655360) (393216) (131072) (131072) (655360) (-917504) (131072) (131072) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .skip
private theorem c_46 : checkTwoVarTree false (917504) (393216) (131072) (131072) (655360) (-983040) (131072) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 3)))
private theorem c_47 : checkTwoVarTree false (851968) (327680) (65536) (65536) (589824) (-851968) (65536) (65536) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_48 : checkTwoVarTree false (983040) (327680) (65536) (65536) (589824) (-884736) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_49 : checkTwoVarTree false (983040) (327680) (65536) (65536) (589824) (-819200) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree false (983040) (327680) (65536) (65536) (589824) (-851968) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX2 t_47 t_50
private theorem c_51 : checkTwoVarTree false (917504) (327680) (131072) (65536) (589824) (-851968) (65536) (65536) t_51 = true := combine_splitX2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨200,-28⟩ ⟨0,0⟩ ⟨8,7⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨13,-7⟩ ⟨0,0⟩ 5) .skip)))
private theorem c_52 : checkTwoVarTree false (917504) (458752) (131072) (65536) (589824) (-851968) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree false (917504) (393216) (131072) (131072) (589824) (-851968) (65536) (65536) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨10,11⟩ 6) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨41,15⟩ ⟨64,0⟩ ⟨0,0⟩ 6) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨120,-45⟩ ⟨0,0⟩ 4) .skip)))) .skip)))
private theorem c_54 : checkTwoVarTree false (917504) (327680) (131072) (65536) (720896) (-851968) (65536) (65536) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨160,56⟩ ⟨0,0⟩ ⟨3,9⟩ 2)) .skip)) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨64,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) .skip)))
private theorem c_55 : checkTwoVarTree false (917504) (458752) (131072) (65536) (720896) (-851968) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree false (917504) (393216) (131072) (131072) (720896) (-851968) (65536) (65536) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_53 t_56
private theorem c_57 : checkTwoVarTree false (917504) (393216) (131072) (131072) (655360) (-851968) (131072) (65536) t_57 = true := combine_splitX3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := .splitY3 t_46 t_57
private theorem c_58 : checkTwoVarTree false (917504) (393216) (131072) (131072) (655360) (-917504) (131072) (131072) t_58 = true := combine_splitY3 (by decide) c_46 c_57
private def t_59 : TwoVarTree := .splitX2 t_45 t_58
private theorem c_59 : checkTwoVarTree false (786432) (393216) (262144) (131072) (655360) (-917504) (131072) (131072) t_59 = true := combine_splitX2 (by decide) c_45 c_58
private def t_60 : TwoVarTree := .splitY2 t_44 t_59
private theorem c_60 : checkTwoVarTree false (786432) (262144) (262144) (262144) (655360) (-917504) (131072) (131072) t_60 = true := combine_splitY2 (by decide) c_44 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-917504) (131072) (131072) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX3 t_60 t_61
private theorem c_62 : checkTwoVarTree false (786432) (262144) (262144) (262144) (786432) (-917504) (262144) (131072) t_62 = true := combine_splitX3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .skip
private theorem c_63 : checkTwoVarTree false (655360) (131072) (131072) (131072) (655360) (-655360) (131072) (131072) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitY3 (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_64 : checkTwoVarTree false (917504) (131072) (131072) (131072) (589824) (-720896) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 .skip .skip))) (.splitX3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))))
private theorem c_65 : checkTwoVarTree false (917504) (131072) (131072) (131072) (720896) (-720896) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitX3 t_64 t_65
private theorem c_66 : checkTwoVarTree false (917504) (131072) (131072) (131072) (655360) (-720896) (131072) (65536) t_66 = true := combine_splitX3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2))
private theorem c_67 : checkTwoVarTree false (917504) (131072) (131072) (131072) (589824) (-589824) (65536) (65536) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 2)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨6,5⟩ 2)) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leaf ⟨184,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2))) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2))))
private theorem c_68 : checkTwoVarTree false (917504) (131072) (131072) (131072) (720896) (-589824) (65536) (65536) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree false (917504) (131072) (131072) (131072) (655360) (-589824) (131072) (65536) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY3 t_66 t_69
private theorem c_70 : checkTwoVarTree false (917504) (131072) (131072) (131072) (655360) (-655360) (131072) (131072) t_70 = true := combine_splitY3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX2 t_63 t_70
private theorem c_71 : checkTwoVarTree false (786432) (131072) (262144) (131072) (655360) (-655360) (131072) (131072) t_71 = true := combine_splitX2 (by decide) c_63 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 .skip (.leaf ⟨200,64⟩ ⟨0,0⟩ ⟨1,2⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_72 : checkTwoVarTree false (655360) (393216) (131072) (131072) (655360) (-720896) (131072) (65536) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 .skip (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))
private theorem c_73 : checkTwoVarTree false (655360) (393216) (131072) (131072) (655360) (-589824) (131072) (65536) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree false (655360) (393216) (131072) (131072) (655360) (-655360) (131072) (131072) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_75 : checkTwoVarTree false (917504) (327680) (131072) (65536) (589824) (-720896) (65536) (65536) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_76 : checkTwoVarTree false (917504) (458752) (131072) (65536) (589824) (-720896) (65536) (65536) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY2 t_75 t_76
private theorem c_77 : checkTwoVarTree false (917504) (393216) (131072) (131072) (589824) (-720896) (65536) (65536) t_77 = true := combine_splitY2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,10⟩ 4) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,10⟩ 4))))
private theorem c_78 : checkTwoVarTree false (851968) (327680) (65536) (65536) (720896) (-720896) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨121,-42⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨128,0⟩ ⟨120,-45⟩ ⟨0,0⟩ 3))))
private theorem c_79 : checkTwoVarTree false (983040) (327680) (65536) (65536) (688128) (-753664) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,11⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,11⟩ 2) .skip))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,11⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨121,-42⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨128,0⟩ ⟨120,-45⟩ ⟨0,0⟩ 6))))
private theorem c_80 : checkTwoVarTree false (983040) (327680) (65536) (65536) (753664) (-753664) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree false (983040) (327680) (65536) (65536) (720896) (-753664) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_82 : checkTwoVarTree false (983040) (327680) (65536) (65536) (688128) (-688128) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨13,5⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 3))) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨120,-45⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_83 : checkTwoVarTree false (983040) (327680) (65536) (65536) (753664) (-688128) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree false (983040) (327680) (65536) (65536) (720896) (-688128) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitY3 t_81 t_84
private theorem c_85 : checkTwoVarTree false (983040) (327680) (65536) (65536) (720896) (-720896) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_81 c_84
private def t_86 : TwoVarTree := .splitX2 t_78 t_85
private theorem c_86 : checkTwoVarTree false (917504) (327680) (131072) (65536) (720896) (-720896) (65536) (65536) t_86 = true := combine_splitX2 (by decide) c_78 c_85
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,10⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_87 : checkTwoVarTree false (851968) (458752) (65536) (65536) (720896) (-720896) (65536) (65536) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨14,-7⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_88 : checkTwoVarTree false (983040) (458752) (65536) (65536) (720896) (-720896) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree false (917504) (458752) (131072) (65536) (720896) (-720896) (65536) (65536) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY2 t_86 t_89
private theorem c_90 : checkTwoVarTree false (917504) (393216) (131072) (131072) (720896) (-720896) (65536) (65536) t_90 = true := combine_splitY2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := .splitX3 t_77 t_90
private theorem c_91 : checkTwoVarTree false (917504) (393216) (131072) (131072) (655360) (-720896) (131072) (65536) t_91 = true := combine_splitX3 (by decide) c_77 c_90
private def t_92 : TwoVarTree := (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨114,-59⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_92 : checkTwoVarTree false (917504) (393216) (131072) (131072) (589824) (-589824) (65536) (65536) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_93 : checkTwoVarTree false (917504) (327680) (131072) (65536) (720896) (-589824) (65536) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_94 : checkTwoVarTree false (917504) (458752) (131072) (65536) (720896) (-589824) (65536) (65536) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree false (917504) (393216) (131072) (131072) (720896) (-589824) (65536) (65536) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX3 t_92 t_95
private theorem c_96 : checkTwoVarTree false (917504) (393216) (131072) (131072) (655360) (-589824) (131072) (65536) t_96 = true := combine_splitX3 (by decide) c_92 c_95
private def t_97 : TwoVarTree := .splitY3 t_91 t_96
private theorem c_97 : checkTwoVarTree false (917504) (393216) (131072) (131072) (655360) (-655360) (131072) (131072) t_97 = true := combine_splitY3 (by decide) c_91 c_96
private def t_98 : TwoVarTree := .splitX2 t_74 t_97
private theorem c_98 : checkTwoVarTree false (786432) (393216) (262144) (131072) (655360) (-655360) (131072) (131072) t_98 = true := combine_splitX2 (by decide) c_74 c_97
private def t_99 : TwoVarTree := .splitY2 t_71 t_98
private theorem c_99 : checkTwoVarTree false (786432) (262144) (262144) (262144) (655360) (-655360) (131072) (131072) t_99 = true := combine_splitY2 (by decide) c_71 c_98
private def t_100 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 (.splitY3 .skip (.splitX2 .skip .skip)) (.splitX2 .skip (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 .skip .skip)) .skip)))) .skip))
private theorem c_100 : checkTwoVarTree false (786432) (131072) (262144) (131072) (917504) (-720896) (131072) (65536) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .skip
private theorem c_101 : checkTwoVarTree false (655360) (393216) (131072) (131072) (917504) (-720896) (131072) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨16,27⟩ 3) .skip) (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨120,-45⟩ ⟨0,0⟩ 2) .skip)))) .skip)))
private theorem c_102 : checkTwoVarTree false (917504) (327680) (131072) (65536) (851968) (-720896) (65536) (65536) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,5⟩ 6)) .skip)) (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨6,5⟩ 3) .skip)) .skip)))
private theorem c_103 : checkTwoVarTree false (917504) (458752) (131072) (65536) (851968) (-720896) (65536) (65536) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree false (917504) (393216) (131072) (131072) (851968) (-720896) (65536) (65536) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .skip
private theorem c_105 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-720896) (65536) (65536) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX3 t_104 t_105
private theorem c_106 : checkTwoVarTree false (917504) (393216) (131072) (131072) (917504) (-720896) (131072) (65536) t_106 = true := combine_splitX3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX2 t_101 t_106
private theorem c_107 : checkTwoVarTree false (786432) (393216) (262144) (131072) (917504) (-720896) (131072) (65536) t_107 = true := combine_splitX2 (by decide) c_101 c_106
private def t_108 : TwoVarTree := .splitY2 t_100 t_107
private theorem c_108 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-720896) (131072) (65536) t_108 = true := combine_splitY2 (by decide) c_100 c_107
private def t_109 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨7,5⟩ 4) .skip)) (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)) (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip .skip)))) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨13,8⟩ 3)) .skip)))))) .skip))
private theorem c_109 : checkTwoVarTree false (786432) (131072) (262144) (131072) (917504) (-589824) (131072) (65536) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)))) .skip)
private theorem c_110 : checkTwoVarTree false (655360) (393216) (131072) (131072) (917504) (-589824) (131072) (65536) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip) (.splitX3 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨7,5⟩ 3) .skip))
private theorem c_111 : checkTwoVarTree false (851968) (327680) (65536) (65536) (851968) (-589824) (65536) (65536) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY2 (.leaf ⟨14,5⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip) .skip))))
private theorem c_112 : checkTwoVarTree false (983040) (327680) (65536) (65536) (819200) (-622592) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨17,23⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨9,12⟩ 2)) .skip)) .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨9,13⟩ 3) .skip)) .skip))))
private theorem c_113 : checkTwoVarTree false (983040) (327680) (65536) (65536) (884736) (-622592) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree false (983040) (327680) (65536) (65536) (851968) (-622592) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_115 : checkTwoVarTree false (983040) (327680) (65536) (65536) (819200) (-557056) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨13,8⟩ 3)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_116 : checkTwoVarTree false (983040) (294912) (65536) (32768) (884736) (-557056) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨81,99⟩ 5) .skip))) (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) .skip) (.splitX2 (.splitY2 (.leaf ⟨14,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) .skip)))
private theorem c_117 : checkTwoVarTree false (983040) (360448) (65536) (32768) (884736) (-557056) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitY2 t_116 t_117
private theorem c_118 : checkTwoVarTree false (983040) (327680) (65536) (65536) (884736) (-557056) (32768) (32768) t_118 = true := combine_splitY2 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitX3 t_115 t_118
private theorem c_119 : checkTwoVarTree false (983040) (327680) (65536) (65536) (851968) (-557056) (65536) (32768) t_119 = true := combine_splitX3 (by decide) c_115 c_118
private def t_120 : TwoVarTree := .splitY3 t_114 t_119
private theorem c_120 : checkTwoVarTree false (983040) (327680) (65536) (65536) (851968) (-589824) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_114 c_119
private def t_121 : TwoVarTree := .splitX2 t_111 t_120
private theorem c_121 : checkTwoVarTree false (917504) (327680) (131072) (65536) (851968) (-589824) (65536) (65536) t_121 = true := combine_splitX2 (by decide) c_111 c_120
private def t_122 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨7,5⟩ 3) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))
private theorem c_122 : checkTwoVarTree false (851968) (458752) (65536) (65536) (851968) (-589824) (65536) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_123 : checkTwoVarTree false (983040) (425984) (65536) (32768) (851968) (-589824) (65536) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_124 : checkTwoVarTree false (983040) (491520) (65536) (32768) (851968) (-589824) (65536) (65536) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree false (983040) (458752) (65536) (65536) (851968) (-589824) (65536) (65536) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitX2 t_122 t_125
private theorem c_126 : checkTwoVarTree false (917504) (458752) (131072) (65536) (851968) (-589824) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_122 c_125
private def t_127 : TwoVarTree := .splitY2 t_121 t_126
private theorem c_127 : checkTwoVarTree false (917504) (393216) (131072) (131072) (851968) (-589824) (65536) (65536) t_127 = true := combine_splitY2 (by decide) c_121 c_126
private def t_128 : TwoVarTree := .skip
private theorem c_128 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-589824) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX3 t_127 t_128
private theorem c_129 : checkTwoVarTree false (917504) (393216) (131072) (131072) (917504) (-589824) (131072) (65536) t_129 = true := combine_splitX3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitX2 t_110 t_129
private theorem c_130 : checkTwoVarTree false (786432) (393216) (262144) (131072) (917504) (-589824) (131072) (65536) t_130 = true := combine_splitX2 (by decide) c_110 c_129
private def t_131 : TwoVarTree := .splitY2 t_109 t_130
private theorem c_131 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-589824) (131072) (65536) t_131 = true := combine_splitY2 (by decide) c_109 c_130
private def t_132 : TwoVarTree := .splitY3 t_108 t_131
private theorem c_132 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-655360) (131072) (131072) t_132 = true := combine_splitY3 (by decide) c_108 c_131
private def t_133 : TwoVarTree := .splitX3 t_99 t_132
private theorem c_133 : checkTwoVarTree false (786432) (262144) (262144) (262144) (786432) (-655360) (262144) (131072) t_133 = true := combine_splitX3 (by decide) c_99 c_132
private def t_134 : TwoVarTree := .splitY3 t_62 t_133
private theorem c_134 : checkTwoVarTree false (786432) (262144) (262144) (262144) (786432) (-786432) (262144) (262144) t_134 = true := combine_splitY3 (by decide) c_62 c_133
private def t_135 : TwoVarTree := .splitX2 t_43 t_134
private theorem c_135 : checkTwoVarTree false (524288) (262144) (524288) (262144) (786432) (-786432) (262144) (262144) t_135 = true := combine_splitX2 (by decide) c_43 c_134
private def t_136 : TwoVarTree := .splitX3 t_42 t_135
private theorem c_136 : checkTwoVarTree false (524288) (262144) (524288) (262144) (524288) (-786432) (524288) (262144) t_136 = true := combine_splitX3 (by decide) c_42 c_135

def s2_tree_76 : TwoVarTree := t_136
theorem s2_cert_76 : checkTwoVarTree false (524288) (262144) (524288) (262144) (524288) (-786432) (524288) (262144) s2_tree_76 = true := c_136

end DualSmale
