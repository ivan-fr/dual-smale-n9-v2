import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) .skip) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_0 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-655360) (393216) (131072) (131072) t_0 = true := by decide +kernel

def s3_tree_56 : TwoVarTree := t_0
theorem s3_cert_56 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (-655360) (393216) (131072) (131072) s3_tree_56 = true := c_0

end DualSmale
