import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-524288) (786432) (524288) (262144) (262144) (-262144) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_1 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (655360) (-393216) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨200,16⟩ ⟨0,0⟩ ⟨2,1⟩ 2))) (.splitX2 .skip (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨200,16⟩ ⟨0,0⟩ ⟨2,1⟩ 2))))
private theorem c_2 : checkTwoVarTree false (-917504) (655360) (131072) (131072) (917504) (-393216) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨208,8⟩ ⟨0,0⟩ ⟨6,3⟩ 5) (.leaf ⟨208,8⟩ ⟨0,0⟩ ⟨6,3⟩ 3)) (.splitY2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,5⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 2))))
private theorem c_3 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (917504) (-393216) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-786432) (655360) (262144) (131072) (917504) (-393216) (131072) (131072) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨204,48⟩ ⟨0,0⟩ ⟨4,3⟩ 3) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,5⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,4⟩ 3)))))
private theorem c_5 : checkTwoVarTree false (-786432) (917504) (262144) (131072) (917504) (-393216) (131072) (131072) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (917504) (-393216) (131072) (131072) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (786432) (-393216) (262144) (131072) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (655360) (-131072) (131072) (131072) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨192,20⟩ ⟨0,0⟩ ⟨7,3⟩ 2)) (.splitX2 .skip (.leaf ⟨200,16⟩ ⟨0,0⟩ ⟨1,1⟩ 2))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 2) .skip))) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) .skip))))
private theorem c_9 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (917504) (-196608) (131072) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)))
private theorem c_10 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (917504) (-65536) (131072) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (917504) (-131072) (131072) (131072) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_8 t_11
private theorem c_12 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (786432) (-131072) (262144) (131072) t_12 = true := combine_splitX3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .splitY3 t_7 t_12
private theorem c_13 : checkTwoVarTree false (-786432) (786432) (262144) (262144) (786432) (-262144) (262144) (262144) t_13 = true := combine_splitY3 (by decide) c_7 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_14 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (655360) (-393216) (131072) (131072) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨208,8⟩ ⟨0,0⟩ ⟨6,3⟩ 3)) .skip) (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)) .skip)
private theorem c_15 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (917504) (-393216) (131072) (131072) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨204,48⟩ ⟨0,0⟩ ⟨4,3⟩ 3) (.leaf ⟨204,-40⟩ ⟨0,0⟩ ⟨2,1⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_16 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (917504) (-458752) (131072) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,5⟩ 6) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 3)))
private theorem c_17 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (917504) (-327680) (131072) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-393216) (917504) (131072) (131072) (917504) (-393216) (131072) (131072) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨204,-40⟩ ⟨0,0⟩ ⟨2,1⟩ 6)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))
private theorem c_19 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (917504) (-458752) (131072) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2) (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 3) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 3))))
private theorem c_20 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (917504) (-327680) (131072) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree false (-131072) (917504) (131072) (131072) (917504) (-393216) (131072) (131072) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_18 t_21
private theorem c_22 : checkTwoVarTree false (-262144) (917504) (262144) (131072) (917504) (-393216) (131072) (131072) t_22 = true := combine_splitX2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitY2 t_15 t_22
private theorem c_23 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (917504) (-393216) (131072) (131072) t_23 = true := combine_splitY2 (by decide) c_15 c_22
private def t_24 : TwoVarTree := .splitX3 t_14 t_23
private theorem c_24 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (786432) (-393216) (262144) (131072) t_24 = true := combine_splitX3 (by decide) c_14 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (655360) (-131072) (131072) (131072) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 2) .skip)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 2) .skip)) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 2) (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 3)) .skip))))
private theorem c_26 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (917504) (-196608) (131072) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_27 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (917504) (-65536) (131072) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (917504) (-131072) (131072) (131072) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_25 t_28
private theorem c_29 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (786432) (-131072) (262144) (131072) t_29 = true := combine_splitX3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY3 t_24 t_29
private theorem c_30 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (786432) (-262144) (262144) (262144) t_30 = true := combine_splitY3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitX2 t_13 t_30
private theorem c_31 : checkTwoVarTree false (-524288) (786432) (524288) (262144) (786432) (-262144) (262144) (262144) t_31 = true := combine_splitX2 (by decide) c_13 c_30
private def t_32 : TwoVarTree := .splitX3 t_0 t_31
private theorem c_32 : checkTwoVarTree false (-524288) (786432) (524288) (262144) (524288) (-262144) (524288) (262144) t_32 = true := combine_splitX3 (by decide) c_0 c_31

def s2_tree_74 : TwoVarTree := t_32
theorem s2_cert_74 : checkTwoVarTree false (-524288) (786432) (524288) (262144) (524288) (-262144) (524288) (262144) s2_tree_74 = true := c_32

end DualSmale
