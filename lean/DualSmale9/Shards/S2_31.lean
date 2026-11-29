import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (131072) (-655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip) .skip)
private theorem c_1 : checkTwoVarTree false (-786432) (131072) (262144) (131072) (393216) (-655360) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_2 : checkTwoVarTree false (-786432) (393216) (262144) (131072) (393216) (-655360) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (393216) (-655360) (131072) (131072) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX3 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (262144) (-655360) (262144) (131072) t_4 = true := combine_splitX3 (by decide) c_0 c_3

def s2_tree_31 : TwoVarTree := t_4
theorem s2_cert_31 : checkTwoVarTree false (-786432) (262144) (262144) (262144) (262144) (-655360) (262144) (131072) s2_tree_31 = true := c_4

end DualSmale
