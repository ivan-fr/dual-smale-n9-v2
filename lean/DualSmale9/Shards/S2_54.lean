import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨128,24⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitX3 .skip (.leaf ⟨124,32⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2))) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)) (.splitY2 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_0 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (-917504) (-131072) (131072) (131072) t_0 = true := by decide +kernel

def s2_tree_54 : TwoVarTree := t_0
theorem s2_cert_54 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (-917504) (-131072) (131072) (131072) s2_tree_54 = true := c_0

end DualSmale
