import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_0 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (262144) (-655360) (262144) (131072) t_0 = true := by decide +kernel

def s2_tree_66 : TwoVarTree := t_0
theorem s2_cert_66 : checkTwoVarTree false (-655360) (655360) (131072) (131072) (262144) (-655360) (262144) (131072) s2_tree_66 = true := c_0

end DualSmale
