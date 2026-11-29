import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (524288) (786432) (524288) (262144) (262144) (-262144) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))
private theorem c_1 : checkTwoVarTree false (262144) (786432) (262144) (262144) (655360) (-393216) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 2)))) .skip) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2))) .skip)))
private theorem c_2 : checkTwoVarTree false (262144) (655360) (262144) (131072) (917504) (-393216) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨204,-16⟩ ⟨0,0⟩ ⟨2,1⟩ 3) (.leaf ⟨204,-44⟩ ⟨0,0⟩ ⟨2,1⟩ 5)))
private theorem c_3 : checkTwoVarTree false (131072) (917504) (131072) (131072) (851968) (-458752) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨13,7⟩ 3) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_4 : checkTwoVarTree false (131072) (917504) (131072) (131072) (983040) (-458752) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (131072) (917504) (131072) (131072) (917504) (-458752) (131072) (65536) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2) (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitX2 .skip (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 3)))))
private theorem c_6 : checkTwoVarTree false (131072) (917504) (131072) (131072) (917504) (-327680) (131072) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree false (131072) (917504) (131072) (131072) (917504) (-393216) (131072) (131072) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨200,44⟩ ⟨0,0⟩ ⟨4,3⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨200,16⟩ ⟨0,0⟩ ⟨4,3⟩ 5) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 2))) (.splitX2 (.splitY3 (.leaf ⟨208,0⟩ ⟨0,0⟩ ⟨2,1⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨208,72⟩ ⟨2,-1⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))))
private theorem c_8 : checkTwoVarTree false (393216) (917504) (131072) (131072) (851968) (-458752) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,7⟩ 3) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨13,7⟩ 4) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_9 : checkTwoVarTree false (393216) (917504) (131072) (131072) (983040) (-458752) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (393216) (917504) (131072) (131072) (917504) (-458752) (131072) (65536) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2)))
private theorem c_11 : checkTwoVarTree false (393216) (917504) (131072) (131072) (851968) (-327680) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,41⟩ 4)))))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_12 : checkTwoVarTree false (393216) (917504) (131072) (131072) (983040) (-360448) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨122,37⟩ 5)) .skip))) (.splitX2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨122,37⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) .skip) .skip))))
private theorem c_13 : checkTwoVarTree false (393216) (917504) (131072) (131072) (983040) (-294912) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (393216) (917504) (131072) (131072) (983040) (-327680) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree false (393216) (917504) (131072) (131072) (917504) (-327680) (131072) (65536) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitY3 t_10 t_15
private theorem c_16 : checkTwoVarTree false (393216) (917504) (131072) (131072) (917504) (-393216) (131072) (131072) t_16 = true := combine_splitY3 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitX2 t_7 t_16
private theorem c_17 : checkTwoVarTree false (262144) (917504) (262144) (131072) (917504) (-393216) (131072) (131072) t_17 = true := combine_splitX2 (by decide) c_7 c_16
private def t_18 : TwoVarTree := .splitY2 t_2 t_17
private theorem c_18 : checkTwoVarTree false (262144) (786432) (262144) (262144) (917504) (-393216) (131072) (131072) t_18 = true := combine_splitY2 (by decide) c_2 c_17
private def t_19 : TwoVarTree := .splitX3 t_1 t_18
private theorem c_19 : checkTwoVarTree false (262144) (786432) (262144) (262144) (786432) (-393216) (262144) (131072) t_19 = true := combine_splitX3 (by decide) c_1 c_18
private def t_20 : TwoVarTree := .skip
private theorem c_20 : checkTwoVarTree false (262144) (786432) (262144) (262144) (655360) (-131072) (131072) (131072) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨212,8⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) .skip)))
private theorem c_21 : checkTwoVarTree false (262144) (655360) (262144) (131072) (917504) (-196608) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 2))) .skip))
private theorem c_22 : checkTwoVarTree false (131072) (917504) (131072) (131072) (917504) (-196608) (131072) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨212,8⟩ ⟨0,0⟩ ⟨1,1⟩ 2) (.leaf ⟨212,8⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) .skip))
private theorem c_23 : checkTwoVarTree false (393216) (917504) (131072) (131072) (917504) (-196608) (131072) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree false (262144) (917504) (262144) (131072) (917504) (-196608) (131072) (65536) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY2 t_21 t_24
private theorem c_25 : checkTwoVarTree false (262144) (786432) (262144) (262144) (917504) (-196608) (131072) (65536) t_25 = true := combine_splitY2 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨204,32⟩ ⟨0,0⟩ ⟨1,1⟩ 1)) .skip)) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX3 (.splitY2 (.leaf ⟨204,32⟩ ⟨0,0⟩ ⟨1,1⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨176,0⟩ ⟨7,-14⟩ ⟨0,0⟩ 2))) .skip)))
private theorem c_26 : checkTwoVarTree false (262144) (786432) (262144) (262144) (917504) (-65536) (131072) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree false (262144) (786432) (262144) (262144) (917504) (-131072) (131072) (131072) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_20 t_27
private theorem c_28 : checkTwoVarTree false (262144) (786432) (262144) (262144) (786432) (-131072) (262144) (131072) t_28 = true := combine_splitX3 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitY3 t_19 t_28
private theorem c_29 : checkTwoVarTree false (262144) (786432) (262144) (262144) (786432) (-262144) (262144) (262144) t_29 = true := combine_splitY3 (by decide) c_19 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_30 : checkTwoVarTree false (655360) (655360) (131072) (131072) (655360) (-393216) (131072) (131072) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_31 : checkTwoVarTree false (917504) (655360) (131072) (131072) (655360) (-393216) (131072) (131072) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (786432) (655360) (262144) (131072) (655360) (-393216) (131072) (131072) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨192,0⟩ ⟨0,0⟩ ⟨11,7⟩ 4)) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 3)))
private theorem c_33 : checkTwoVarTree false (655360) (589824) (131072) (65536) (851968) (-458752) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨192,0⟩ ⟨0,0⟩ ⟨11,7⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_34 : checkTwoVarTree false (655360) (720896) (131072) (65536) (851968) (-458752) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (655360) (655360) (131072) (131072) (851968) (-458752) (65536) (65536) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX2 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨7,3⟩ 3)) .skip))) (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨7,3⟩ 2) .skip)) (.splitY3 (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨14,7⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip) (.splitX3 (.splitY2 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨7,3⟩ 3) (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨7,3⟩ 3)) .skip))))
private theorem c_36 : checkTwoVarTree false (655360) (655360) (131072) (131072) (983040) (-458752) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX3 t_35 t_36
private theorem c_37 : checkTwoVarTree false (655360) (655360) (131072) (131072) (917504) (-458752) (131072) (65536) t_37 = true := combine_splitX3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2) (.splitY3 (.leaf ⟨148,0⟩ ⟨2,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_38 : checkTwoVarTree false (655360) (655360) (131072) (131072) (851968) (-327680) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,3⟩ 3) (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,3⟩ 2)) .skip))
private theorem c_39 : checkTwoVarTree false (655360) (589824) (131072) (65536) (983040) (-360448) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.leaf ⟨184,4⟩ ⟨0,0⟩ ⟨10,5⟩ 2) .skip)
private theorem c_40 : checkTwoVarTree false (589824) (720896) (65536) (65536) (983040) (-360448) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,3⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_41 : checkTwoVarTree false (720896) (720896) (65536) (65536) (950272) (-360448) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨27,-11⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) .skip)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨120,45⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨120,45⟩ 6)))
private theorem c_42 : checkTwoVarTree false (720896) (720896) (65536) (65536) (1015808) (-376832) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨144,0⟩ 3) (.leaf ⟨13,-5⟩ ⟨0,0⟩ ⟨128,0⟩ 8)) (.leaf ⟨15,-5⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,42⟩ 2) .skip) (.splitX3 (.splitY3 (.leaf ⟨49,-18⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.leaf ⟨13,-5⟩ ⟨7,-14⟩ ⟨128,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨5,-12⟩ ⟨80,-4⟩ 6) .skip))) .skip)))
private theorem c_43 : checkTwoVarTree false (720896) (720896) (65536) (65536) (1015808) (-344064) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree false (720896) (720896) (65536) (65536) (1015808) (-360448) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX3 t_41 t_44
private theorem c_45 : checkTwoVarTree false (720896) (720896) (65536) (65536) (983040) (-360448) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_41 c_44
private def t_46 : TwoVarTree := .splitX2 t_40 t_45
private theorem c_46 : checkTwoVarTree false (655360) (720896) (131072) (65536) (983040) (-360448) (65536) (32768) t_46 = true := combine_splitX2 (by decide) c_40 c_45
private def t_47 : TwoVarTree := .splitY2 t_39 t_46
private theorem c_47 : checkTwoVarTree false (655360) (655360) (131072) (131072) (983040) (-360448) (65536) (32768) t_47 = true := combine_splitY2 (by decide) c_39 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨200,8⟩ ⟨0,0⟩ ⟨7,3⟩ 3) (.splitY3 .skip .skip))) (.splitX2 (.splitX3 (.leaf ⟨200,8⟩ ⟨0,0⟩ ⟨7,3⟩ 2) (.splitY3 .skip .skip)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨11,-11⟩ ⟨0,0⟩ 2) .skip))) .skip))))
private theorem c_48 : checkTwoVarTree false (655360) (655360) (131072) (131072) (983040) (-294912) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree false (655360) (655360) (131072) (131072) (983040) (-327680) (65536) (65536) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX3 t_38 t_49
private theorem c_50 : checkTwoVarTree false (655360) (655360) (131072) (131072) (917504) (-327680) (131072) (65536) t_50 = true := combine_splitX3 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitY3 t_37 t_50
private theorem c_51 : checkTwoVarTree false (655360) (655360) (131072) (131072) (917504) (-393216) (131072) (131072) t_51 = true := combine_splitY3 (by decide) c_37 c_50
private def t_52 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_52 : checkTwoVarTree false (851968) (589824) (65536) (65536) (851968) (-491520) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_53 : checkTwoVarTree false (851968) (589824) (65536) (65536) (851968) (-425984) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree false (851968) (589824) (65536) (65536) (851968) (-458752) (65536) (65536) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_55 : checkTwoVarTree false (851968) (589824) (65536) (65536) (983040) (-491520) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))) .skip)
private theorem c_56 : checkTwoVarTree false (851968) (589824) (65536) (65536) (983040) (-425984) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree false (851968) (589824) (65536) (65536) (983040) (-458752) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX3 t_54 t_57
private theorem c_58 : checkTwoVarTree false (851968) (589824) (65536) (65536) (917504) (-458752) (131072) (65536) t_58 = true := combine_splitX3 (by decide) c_54 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree false (851968) (589824) (65536) (65536) (851968) (-327680) (65536) (65536) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,3⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_60 : checkTwoVarTree false (851968) (589824) (65536) (65536) (950272) (-360448) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 .skip (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨176,0⟩ 3)) .skip)) (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨176,0⟩ 4)) .skip) (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip)) .skip)))
private theorem c_61 : checkTwoVarTree false (851968) (589824) (65536) (65536) (1015808) (-376832) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨44,0⟩ ⟨0,0⟩ ⟨121,42⟩ 4) .skip) (.splitX3 (.splitY3 (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨144,0⟩ 4) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3)))) .skip))
private theorem c_62 : checkTwoVarTree false (851968) (557056) (65536) (32768) (1015808) (-344064) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨144,0⟩ 3) (.leafQ3 4)) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)) .skip))
private theorem c_63 : checkTwoVarTree false (851968) (622592) (65536) (32768) (1015808) (-344064) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree false (851968) (589824) (65536) (65536) (1015808) (-344064) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitY3 t_61 t_64
private theorem c_65 : checkTwoVarTree false (851968) (589824) (65536) (65536) (1015808) (-360448) (32768) (32768) t_65 = true := combine_splitY3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitX3 t_60 t_65
private theorem c_66 : checkTwoVarTree false (851968) (589824) (65536) (65536) (983040) (-360448) (65536) (32768) t_66 = true := combine_splitX3 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨105,-73⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨68,0⟩ ⟨39,-27⟩ ⟨0,0⟩ 5) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨20,0⟩ ⟨13,-9⟩ ⟨0,0⟩ 5) .skip) .skip)))))
private theorem c_67 : checkTwoVarTree false (851968) (589824) (65536) (65536) (950272) (-311296) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨128,0⟩ ⟨105,-74⟩ ⟨0,0⟩ 5) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨39,-27⟩ ⟨0,0⟩ 2) .skip) .skip) .skip))))
private theorem c_68 : checkTwoVarTree false (851968) (589824) (65536) (65536) (950272) (-278528) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree false (851968) (589824) (65536) (65536) (950272) (-294912) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) .skip) .skip))) .skip)
private theorem c_70 : checkTwoVarTree false (851968) (589824) (65536) (65536) (1015808) (-294912) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree false (851968) (589824) (65536) (65536) (983040) (-294912) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY3 t_66 t_71
private theorem c_72 : checkTwoVarTree false (851968) (589824) (65536) (65536) (983040) (-327680) (65536) (65536) t_72 = true := combine_splitY3 (by decide) c_66 c_71
private def t_73 : TwoVarTree := .splitX3 t_59 t_72
private theorem c_73 : checkTwoVarTree false (851968) (589824) (65536) (65536) (917504) (-327680) (131072) (65536) t_73 = true := combine_splitX3 (by decide) c_59 c_72
private def t_74 : TwoVarTree := .splitY3 t_58 t_73
private theorem c_74 : checkTwoVarTree false (851968) (589824) (65536) (65536) (917504) (-393216) (131072) (131072) t_74 = true := combine_splitY3 (by decide) c_58 c_73
private def t_75 : TwoVarTree := .skip
private theorem c_75 : checkTwoVarTree false (983040) (589824) (65536) (65536) (917504) (-393216) (131072) (131072) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree false (917504) (589824) (131072) (65536) (917504) (-393216) (131072) (131072) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨64,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) .skip) (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 3) .skip) .skip) .skip) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) .skip) .skip)))
private theorem c_77 : checkTwoVarTree false (851968) (720896) (65536) (65536) (917504) (-458752) (131072) (65536) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip)
private theorem c_78 : checkTwoVarTree false (851968) (720896) (65536) (65536) (851968) (-327680) (65536) (65536) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨13,-5⟩ ⟨0,0⟩ ⟨176,0⟩ 8) .skip) (.leaf ⟨27,-11⟩ ⟨15,-28⟩ ⟨128,0⟩ 2))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨14,-5⟩ ⟨17,-27⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨13,-24⟩ ⟨128,0⟩ 4)) (.splitY2 (.leafQ3 4) (.leaf ⟨32,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 3))) .skip) .skip))) .skip)
private theorem c_79 : checkTwoVarTree false (851968) (720896) (65536) (65536) (983040) (-360448) (65536) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨32,0⟩ ⟨6,-5⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) .skip) .skip) .skip) .skip) .skip))
private theorem c_80 : checkTwoVarTree false (851968) (720896) (65536) (65536) (983040) (-294912) (65536) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY3 t_79 t_80
private theorem c_81 : checkTwoVarTree false (851968) (720896) (65536) (65536) (983040) (-327680) (65536) (65536) t_81 = true := combine_splitY3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX3 t_78 t_81
private theorem c_82 : checkTwoVarTree false (851968) (720896) (65536) (65536) (917504) (-327680) (131072) (65536) t_82 = true := combine_splitX3 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitY3 t_77 t_82
private theorem c_83 : checkTwoVarTree false (851968) (720896) (65536) (65536) (917504) (-393216) (131072) (131072) t_83 = true := combine_splitY3 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree false (983040) (720896) (65536) (65536) (917504) (-393216) (131072) (131072) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree false (917504) (720896) (131072) (65536) (917504) (-393216) (131072) (131072) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY2 t_76 t_85
private theorem c_86 : checkTwoVarTree false (917504) (655360) (131072) (131072) (917504) (-393216) (131072) (131072) t_86 = true := combine_splitY2 (by decide) c_76 c_85
private def t_87 : TwoVarTree := .splitX2 t_51 t_86
private theorem c_87 : checkTwoVarTree false (786432) (655360) (262144) (131072) (917504) (-393216) (131072) (131072) t_87 = true := combine_splitX2 (by decide) c_51 c_86
private def t_88 : TwoVarTree := .splitX3 t_32 t_87
private theorem c_88 : checkTwoVarTree false (786432) (655360) (262144) (131072) (786432) (-393216) (262144) (131072) t_88 = true := combine_splitX3 (by decide) c_32 c_87
private def t_89 : TwoVarTree := .skip
private theorem c_89 : checkTwoVarTree false (786432) (655360) (262144) (131072) (655360) (-131072) (131072) (131072) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨148,0⟩ ⟨2,-1⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨200,28⟩ ⟨0,0⟩ ⟨3,2⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip))) .skip))
private theorem c_90 : checkTwoVarTree false (655360) (655360) (131072) (131072) (917504) (-196608) (131072) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) .skip) .skip)) .skip) (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) .skip) (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) .skip) .skip)) .skip))
private theorem c_91 : checkTwoVarTree false (917504) (655360) (131072) (131072) (917504) (-196608) (131072) (65536) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (786432) (655360) (262144) (131072) (917504) (-196608) (131072) (65536) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨212,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨176,0⟩ ⟨13,-9⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨49,-41⟩ ⟨0,0⟩ 2) .skip) .skip) .skip) .skip)))
private theorem c_93 : checkTwoVarTree false (786432) (655360) (262144) (131072) (917504) (-65536) (131072) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree false (786432) (655360) (262144) (131072) (917504) (-131072) (131072) (131072) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitX3 t_89 t_94
private theorem c_95 : checkTwoVarTree false (786432) (655360) (262144) (131072) (786432) (-131072) (262144) (131072) t_95 = true := combine_splitX3 (by decide) c_89 c_94
private def t_96 : TwoVarTree := .splitY3 t_88 t_95
private theorem c_96 : checkTwoVarTree false (786432) (655360) (262144) (131072) (786432) (-262144) (262144) (262144) t_96 = true := combine_splitY3 (by decide) c_88 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨204,0⟩ ⟨7,-9⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))) .skip)
private theorem c_97 : checkTwoVarTree false (655360) (917504) (131072) (131072) (655360) (-393216) (131072) (131072) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 2)) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨160,-56⟩ ⟨3,-9⟩ ⟨0,0⟩ 2) (.leaf ⟨144,0⟩ ⟨10,-11⟩ ⟨0,0⟩ 3)) .skip) .skip)) .skip)
private theorem c_98 : checkTwoVarTree false (655360) (917504) (131072) (131072) (851968) (-458752) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,7⟩ 5) .skip) (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨7,3⟩ 3) .skip)) (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) .skip) (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,3⟩ 4) .skip) .skip))) .skip)
private theorem c_99 : checkTwoVarTree false (655360) (917504) (131072) (131072) (983040) (-458752) (65536) (65536) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX3 t_98 t_99
private theorem c_100 : checkTwoVarTree false (655360) (917504) (131072) (131072) (917504) (-458752) (131072) (65536) t_100 = true := combine_splitX3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨96,0⟩ ⟨10,-11⟩ ⟨0,0⟩ 7) .skip) .skip))
private theorem c_101 : checkTwoVarTree false (655360) (851968) (131072) (65536) (851968) (-327680) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.leaf ⟨184,4⟩ ⟨0,0⟩ ⟨10,5⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,41⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,41⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,42⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))
private theorem c_102 : checkTwoVarTree false (589824) (851968) (65536) (65536) (983040) (-360448) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨120,45⟩ 4) .skip) (.splitX3 (.leaf ⟨41,-15⟩ ⟨0,0⟩ ⟨64,0⟩ 6) .skip))) .skip) .skip)
private theorem c_103 : checkTwoVarTree false (720896) (851968) (65536) (65536) (983040) (-360448) (65536) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree false (655360) (851968) (131072) (65536) (983040) (-360448) (65536) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨200,8⟩ ⟨0,0⟩ ⟨7,3⟩ 2) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨61,19⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨61,19⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨122,37⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) .skip)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨10,-11⟩ ⟨0,0⟩ 6) .skip) .skip) .skip) .skip)))
private theorem c_105 : checkTwoVarTree false (655360) (851968) (131072) (65536) (983040) (-294912) (65536) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY3 t_104 t_105
private theorem c_106 : checkTwoVarTree false (655360) (851968) (131072) (65536) (983040) (-327680) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX3 t_101 t_106
private theorem c_107 : checkTwoVarTree false (655360) (851968) (131072) (65536) (917504) (-327680) (131072) (65536) t_107 = true := combine_splitX3 (by decide) c_101 c_106
private def t_108 : TwoVarTree := .skip
private theorem c_108 : checkTwoVarTree false (655360) (983040) (131072) (65536) (917504) (-327680) (131072) (65536) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree false (655360) (917504) (131072) (131072) (917504) (-327680) (131072) (65536) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY3 t_100 t_109
private theorem c_110 : checkTwoVarTree false (655360) (917504) (131072) (131072) (917504) (-393216) (131072) (131072) t_110 = true := combine_splitY3 (by decide) c_100 c_109
private def t_111 : TwoVarTree := .splitX3 t_97 t_110
private theorem c_111 : checkTwoVarTree false (655360) (917504) (131072) (131072) (786432) (-393216) (262144) (131072) t_111 = true := combine_splitX3 (by decide) c_97 c_110
private def t_112 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip)) .skip) .skip)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) .skip)))
private theorem c_112 : checkTwoVarTree false (655360) (917504) (131072) (131072) (786432) (-131072) (262144) (131072) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY3 t_111 t_112
private theorem c_113 : checkTwoVarTree false (655360) (917504) (131072) (131072) (786432) (-262144) (262144) (262144) t_113 = true := combine_splitY3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .skip
private theorem c_114 : checkTwoVarTree false (917504) (917504) (131072) (131072) (786432) (-262144) (262144) (262144) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree false (786432) (917504) (262144) (131072) (786432) (-262144) (262144) (262144) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY2 t_96 t_115
private theorem c_116 : checkTwoVarTree false (786432) (786432) (262144) (262144) (786432) (-262144) (262144) (262144) t_116 = true := combine_splitY2 (by decide) c_96 c_115
private def t_117 : TwoVarTree := .splitX2 t_29 t_116
private theorem c_117 : checkTwoVarTree false (524288) (786432) (524288) (262144) (786432) (-262144) (262144) (262144) t_117 = true := combine_splitX2 (by decide) c_29 c_116
private def t_118 : TwoVarTree := .splitX3 t_0 t_117
private theorem c_118 : checkTwoVarTree false (524288) (786432) (524288) (262144) (524288) (-262144) (524288) (262144) t_118 = true := combine_splitX3 (by decide) c_0 c_117

def s2_tree_119 : TwoVarTree := t_118
theorem s2_cert_119 : checkTwoVarTree false (524288) (786432) (524288) (262144) (524288) (-262144) (524288) (262144) s2_tree_119 = true := c_118

end DualSmale
