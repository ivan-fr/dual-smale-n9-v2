import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨126,8⟩ ⟨-1,-1⟩ ⟨-1,1⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨52,-40⟩ ⟨-1,0⟩ ⟨1,1⟩ 3) .skip) .skip)))) .skip)) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_0 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-917504) (131072) (131072) (131072) t_0 = true := by decide +kernel

def s3_tree_57 : TwoVarTree := t_0
theorem s3_cert_57 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-917504) (131072) (131072) (131072) s3_tree_57 = true := c_0

end DualSmale
