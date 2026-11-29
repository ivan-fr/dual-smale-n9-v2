import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-393216) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-393216) (655360) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨120,0⟩ ⟨121,-73⟩ ⟨0,0⟩ 1))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_2 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-393216) (655360) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (786432) (393216) (262144) (131072) (-393216) (655360) (131072) (131072) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-393216) (655360) (131072) (131072) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-131072) (655360) (131072) (131072) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-262144) (655360) (262144) (131072) t_6 = true := combine_splitX3 (by decide) c_4 c_5

def s3_tree_159 : TwoVarTree := t_6
theorem s3_cert_159 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-262144) (655360) (262144) (131072) s3_tree_159 = true := c_6

end DualSmale
