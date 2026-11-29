import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-65536) (65536) (65536) t_0 = true := by decide +kernel

def s2_tree_101 : TwoVarTree := t_0
theorem s2_cert_101 : checkTwoVarTree false (131072) (917504) (131072) (131072) (-851968) (-65536) (65536) (65536) s2_tree_101 = true := c_0

end DualSmale
