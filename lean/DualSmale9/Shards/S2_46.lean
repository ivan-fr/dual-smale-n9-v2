import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (262144) (-262144) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (655360) (-393216) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨22,17⟩ 2) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨49,41⟩ 4) (.leaf ⟨63,2⟩ ⟨0,0⟩ ⟨54,40⟩ 5))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,34⟩ 3) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_2 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (851968) (-458752) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨22,17⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨63,53⟩ 8)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨88,0⟩ ⟨0,0⟩ ⟨25,19⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_3 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (851968) (-458752) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (851968) (-458752) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨107,71⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨53,36⟩ 2) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨73,-33⟩ ⟨0,0⟩ ⟨12,0⟩ 1) .skip) .skip)))
private theorem c_5 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (983040) (-458752) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (917504) (-458752) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree false (-655360) (131072) (131072) (131072) (917504) (-458752) (131072) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (917504) (-458752) (131072) (65536) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)))
private theorem c_9 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (851968) (-458752) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨69,-49⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) .skip) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_10 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (983040) (-491520) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)))
private theorem c_11 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (983040) (-425984) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (983040) (-458752) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_9 t_12
private theorem c_13 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (917504) (-458752) (131072) (65536) t_13 = true := combine_splitX3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip)) .skip)
private theorem c_14 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (917504) (-458752) (131072) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (917504) (-458752) (131072) (65536) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_8 t_15
private theorem c_16 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-458752) (131072) (65536) t_16 = true := combine_splitY2 (by decide) c_8 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,5⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 2))) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,5⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,4⟩ 2))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_17 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-327680) (131072) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-393216) (131072) (131072) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX3 t_1 t_18
private theorem c_19 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (786432) (-393216) (262144) (131072) t_19 = true := combine_splitX3 (by decide) c_1 c_18
private def t_20 : TwoVarTree := .skip
private theorem c_20 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (655360) (-131072) (131072) (131072) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨192,16⟩ ⟨0,0⟩ ⟨7,3⟩ 2) .skip)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨192,16⟩ ⟨0,0⟩ ⟨7,3⟩ 2) .skip)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨184,16⟩ ⟨0,0⟩ ⟨7,3⟩ 2) .skip))))
private theorem c_21 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-196608) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)))
private theorem c_22 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-65536) (131072) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY3 t_21 t_22
private theorem c_23 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (917504) (-131072) (131072) (131072) t_23 = true := combine_splitY3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_20 t_23
private theorem c_24 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (786432) (-131072) (262144) (131072) t_24 = true := combine_splitX3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY3 t_19 t_24
private theorem c_25 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (786432) (-262144) (262144) (262144) t_25 = true := combine_splitY3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree false (-262144) (262144) (262144) (262144) (786432) (-262144) (262144) (262144) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (786432) (-262144) (262144) (262144) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX3 t_0 t_27
private theorem c_28 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (524288) (-262144) (524288) (262144) t_28 = true := combine_splitX3 (by decide) c_0 c_27

def s2_tree_46 : TwoVarTree := t_28
theorem s2_cert_46 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (524288) (-262144) (524288) (262144) s2_tree_46 = true := c_28

end DualSmale
