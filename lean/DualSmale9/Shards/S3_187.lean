import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_0 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-851968) (65536) (65536) (65536) t_0 = true := by decide +kernel

def s3_tree_187 : TwoVarTree := t_0
theorem s3_cert_187 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-851968) (65536) (65536) (65536) s3_tree_187 = true := c_0

end DualSmale
