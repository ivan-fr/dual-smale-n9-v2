import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨0,1⟩ 5)))
private theorem c_0 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (131072) (-851968) (131072) (65536) t_0 = true := by decide +kernel

def s2_tree_8 : TwoVarTree := t_0
theorem s2_cert_8 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (131072) (-851968) (131072) (65536) s2_tree_8 = true := c_0

end DualSmale
