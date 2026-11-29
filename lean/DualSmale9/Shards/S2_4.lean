import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitY3 (.splitX2 (.splitX3 .skip (.leaf ⟨62,40⟩ ⟨0,-1⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip)) (.splitX2 (.leaf ⟨120,0⟩ ⟨-1,-1⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨148,56⟩ ⟨0,-1⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_0 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-917504) (-458752) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨72,-28⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨77,-24⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_1 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-917504) (-327680) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-917504) (-393216) (131072) (131072) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨152,-90⟩ ⟨-1,0⟩ ⟨0,1⟩ 2)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_3 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-917504) (-458752) (131072) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_4 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-917504) (-327680) (131072) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (-917504) (-393216) (131072) (131072) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 4))) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_6 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (-917504) (-393216) (131072) (131072) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (-917504) (-393216) (131072) (131072) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-917504) (-393216) (131072) (131072) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_9 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-655360) (-393216) (131072) (131072) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-786432) (-393216) (262144) (131072) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)
private theorem c_11 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-917504) (-196608) (131072) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_12 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (-917504) (-196608) (131072) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-917504) (-196608) (131072) (65536) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)
private theorem c_14 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (-917504) (-65536) (131072) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) (.splitY2 (.leaf ⟨64,-42⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨110,6⟩ ⟨0,0⟩ ⟨-1,1⟩ 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitY3 (.leaf ⟨112,32⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitY2 .skip (.splitX2 (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨-1,1⟩ 3) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_15 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (-917504) (-65536) (131072) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-917504) (-65536) (131072) (65536) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-917504) (-131072) (131072) (131072) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-655360) (-131072) (131072) (131072) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-786432) (-131072) (262144) (131072) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_10 t_19
private theorem c_20 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (-786432) (-262144) (262144) (262144) t_20 = true := combine_splitY3 (by decide) c_10 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree false (-262144) (262144) (262144) (262144) (-786432) (-262144) (262144) (262144) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (-786432) (-262144) (262144) (262144) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (-262144) (-262144) (262144) (262144) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (-524288) (-262144) (524288) (262144) t_24 = true := combine_splitX3 (by decide) c_22 c_23

def s2_tree_4 : TwoVarTree := t_24
theorem s2_cert_4 : checkTwoVarTree false (-524288) (262144) (524288) (262144) (-524288) (-262144) (524288) (262144) s2_tree_4 = true := c_24

end DualSmale
