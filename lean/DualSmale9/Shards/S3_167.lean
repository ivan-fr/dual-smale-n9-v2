import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 1) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 1))) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨204,-40⟩ ⟨1,-1⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2))))))
private theorem c_0 : checkTwoVarTree true (786432) (131072) (262144) (131072) (655360) (393216) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitY2 (.leaf ⟨204,20⟩ ⟨0,0⟩ ⟨1,0⟩ 2) (.leaf ⟨204,20⟩ ⟨0,0⟩ ⟨1,0⟩ 3))))
private theorem c_1 : checkTwoVarTree true (655360) (393216) (131072) (131072) (655360) (393216) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 1) (.leaf ⟨176,0⟩ ⟨14,-7⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨204,-4⟩ ⟨8,-5⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip))))))
private theorem c_2 : checkTwoVarTree true (917504) (393216) (131072) (131072) (655360) (393216) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (786432) (393216) (262144) (131072) (655360) (393216) (131072) (131072) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (786432) (262144) (262144) (262144) (655360) (393216) (131072) (131072) t_4 = true := combine_splitY2 (by decide) c_0 c_3

def s3_tree_167 : TwoVarTree := t_4
theorem s3_cert_167 : checkTwoVarTree true (786432) (262144) (262144) (262144) (655360) (393216) (131072) (131072) s3_tree_167 = true := c_4

end DualSmale
