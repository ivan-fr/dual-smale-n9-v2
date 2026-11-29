import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) .skip)
private theorem c_0 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (-393216) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (-393216) (655360) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-393216) (655360) (131072) (131072) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-131072) (655360) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-262144) (655360) (262144) (131072) t_4 = true := combine_splitX3 (by decide) c_2 c_3

def s3_tree_5 : TwoVarTree := t_4
theorem s3_cert_5 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (-262144) (655360) (262144) (131072) s3_tree_5 = true := c_4

end DualSmale
