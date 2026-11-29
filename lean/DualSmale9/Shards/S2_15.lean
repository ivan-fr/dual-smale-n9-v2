import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (131072) (-851968) (131072) (65536) t_0 = true := by decide +kernel

def s2_tree_15 : TwoVarTree := t_0
theorem s2_cert_15 : checkTwoVarTree false (-917504) (393216) (131072) (131072) (131072) (-851968) (131072) (65536) s2_tree_15 = true := c_0

end DualSmale
