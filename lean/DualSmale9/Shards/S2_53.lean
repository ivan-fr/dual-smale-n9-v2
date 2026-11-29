import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-655360) (-393216) (131072) (131072) t_0 = true := by decide +kernel

def s2_tree_53 : TwoVarTree := t_0
theorem s2_cert_53 : checkTwoVarTree false (-262144) (786432) (262144) (262144) (-655360) (-393216) (131072) (131072) s2_tree_53 = true := c_0

end DualSmale
