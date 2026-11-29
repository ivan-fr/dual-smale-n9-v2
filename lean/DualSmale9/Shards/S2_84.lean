import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leafQ3 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))))
private theorem c_0 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-458752) (131072) (65536) t_0 = true := by decide +kernel

def s2_tree_84 : TwoVarTree := t_0
theorem s2_cert_84 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-458752) (131072) (65536) s2_tree_84 = true := c_0

end DualSmale
