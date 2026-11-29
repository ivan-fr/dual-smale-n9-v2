import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) .skip)))
private theorem c_0 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-65536) (65536) (65536) t_0 = true := by decide +kernel

def s2_tree_110 : TwoVarTree := t_0
theorem s2_cert_110 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-65536) (65536) (65536) s2_tree_110 = true := c_0

end DualSmale
