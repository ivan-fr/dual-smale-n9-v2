import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (786432) (262144) (262144) (262144) (655360) (131072) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 1))) .skip)) (.splitX2 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨212,-8⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) .skip) (.splitX2 (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3))) (.splitY3 .skip (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitX3 (.leaf ⟨200,-28⟩ ⟨0,0⟩ ⟨3,-2⟩ 3) .skip) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨200,-28⟩ ⟨3,-2⟩ ⟨0,0⟩ 2) .skip)) .skip)))))))
private theorem c_1 : checkTwoVarTree true (786432) (131072) (262144) (131072) (917504) (131072) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨204,-40⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨204,-40⟩ ⟨0,0⟩ ⟨1,-1⟩ 2)) .skip) (.splitX3 (.splitY2 (.leaf ⟨212,-8⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨212,-8⟩ ⟨0,0⟩ ⟨1,-1⟩ 4)) (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨200,-28⟩ ⟨0,0⟩ ⟨3,-2⟩ 2) .skip))))))
private theorem c_2 : checkTwoVarTree true (655360) (393216) (131072) (131072) (917504) (131072) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 1) (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨204,-4⟩ ⟨8,-5⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨114,-59⟩ ⟨0,0⟩ 1) .skip)))) .skip)
private theorem c_3 : checkTwoVarTree true (917504) (393216) (131072) (131072) (917504) (65536) (131072) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨204,-4⟩ ⟨8,-5⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨114,-59⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_4 : checkTwoVarTree true (917504) (393216) (131072) (131072) (851968) (196608) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (917504) (393216) (131072) (131072) (983040) (163840) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨200,-28⟩ ⟨0,0⟩ ⟨3,-2⟩ 5) .skip) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨200,-8⟩ ⟨7,-3⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨184,-4⟩ ⟨10,-5⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))) .skip))
private theorem c_6 : checkTwoVarTree true (917504) (327680) (131072) (65536) (983040) (229376) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨200,-28⟩ ⟨0,0⟩ ⟨3,-2⟩ 3)) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 8) .skip) .skip)) .skip)))
private theorem c_7 : checkTwoVarTree true (917504) (458752) (131072) (65536) (983040) (229376) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (917504) (393216) (131072) (131072) (983040) (229376) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (917504) (393216) (131072) (131072) (983040) (196608) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX3 t_4 t_9
private theorem c_10 : checkTwoVarTree true (917504) (393216) (131072) (131072) (917504) (196608) (131072) (65536) t_10 = true := combine_splitX3 (by decide) c_4 c_9
private def t_11 : TwoVarTree := .splitY3 t_3 t_10
private theorem c_11 : checkTwoVarTree true (917504) (393216) (131072) (131072) (917504) (131072) (131072) (131072) t_11 = true := combine_splitY3 (by decide) c_3 c_10
private def t_12 : TwoVarTree := .splitX2 t_2 t_11
private theorem c_12 : checkTwoVarTree true (786432) (393216) (262144) (131072) (917504) (131072) (131072) (131072) t_12 = true := combine_splitX2 (by decide) c_2 c_11
private def t_13 : TwoVarTree := .splitY2 t_1 t_12
private theorem c_13 : checkTwoVarTree true (786432) (262144) (262144) (262144) (917504) (131072) (131072) (131072) t_13 = true := combine_splitY2 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .splitX3 t_0 t_13
private theorem c_14 : checkTwoVarTree true (786432) (262144) (262144) (262144) (786432) (131072) (262144) (131072) t_14 = true := combine_splitX3 (by decide) c_0 c_13

def s3_tree_166 : TwoVarTree := t_14
theorem s3_cert_166 : checkTwoVarTree true (786432) (262144) (262144) (262144) (786432) (131072) (262144) (131072) s3_tree_166 = true := c_14

end DualSmale
