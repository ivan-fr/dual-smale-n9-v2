import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))))
private theorem c_0 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-327680) (131072) (65536) t_0 = true := by decide +kernel

def s2_tree_87 : TwoVarTree := t_0
theorem s2_cert_87 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-327680) (131072) (65536) s2_tree_87 = true := c_0

end DualSmale
