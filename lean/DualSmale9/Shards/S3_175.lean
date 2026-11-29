import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (131072) (131072) (131072) (393216) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨204,-40⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 7) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (917504) (131072) (131072) (131072) (327680) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨204,-40⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.splitY3 (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-3⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨208,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip)) (.splitY3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip))))))
private theorem c_2 : checkTwoVarTree true (917504) (131072) (131072) (131072) (458752) (851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (917504) (131072) (131072) (131072) (393216) (851968) (131072) (65536) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) .skip) .skip) (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨184,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 4)) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨72,-17⟩ ⟨0,0⟩ ⟨0,-4⟩ 3) (.leaf ⟨72,-17⟩ ⟨0,0⟩ ⟨0,-4⟩ 3))) .skip))) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨61,-2⟩ ⟨0,0⟩ ⟨0,-4⟩ 4) .skip) .skip) .skip)) (.splitY2 .skip (.splitX2 .skip .skip)))))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) .skip)) (.splitY2 .skip (.splitX2 .skip .skip))) .skip))))
private theorem c_4 : checkTwoVarTree true (917504) (131072) (131072) (131072) (393216) (983040) (131072) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (917504) (131072) (131072) (131072) (393216) (917504) (131072) (131072) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (786432) (131072) (262144) (131072) (393216) (917504) (131072) (131072) t_6 = true := combine_splitX2 (by decide) c_0 c_5

def s3_tree_175 : TwoVarTree := t_6
theorem s3_cert_175 : checkTwoVarTree true (786432) (131072) (262144) (131072) (393216) (917504) (131072) (131072) s3_tree_175 = true := c_6

end DualSmale
