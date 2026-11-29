import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (262144) (-655360) (262144) (131072) t_0 = true := by decide +kernel

def s2_tree_61 : TwoVarTree := t_0
theorem s2_cert_61 : checkTwoVarTree false (-917504) (589824) (131072) (65536) (262144) (-655360) (262144) (131072) s2_tree_61 = true := c_0

end DualSmale
