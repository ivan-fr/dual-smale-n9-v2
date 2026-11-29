import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨140,28⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 4)) (.splitY3 .skip (.leaf ⟨158,18⟩ ⟨0,0⟩ ⟨0,-1⟩ 3))))) .skip) (.splitX2 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) .skip))
private theorem c_0 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (-917504) (-393216) (131072) (131072) t_0 = true := by decide +kernel

def s2_tree_50 : TwoVarTree := t_0
theorem s2_cert_50 : checkTwoVarTree false (-262144) (655360) (262144) (131072) (-917504) (-393216) (131072) (131072) s2_tree_50 = true := c_0

end DualSmale
