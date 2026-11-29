import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨200,-16⟩ ⟨0,0⟩ ⟨11,-7⟩ 4) .skip)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨144,-4⟩ ⟨0,0⟩ ⟨75,-52⟩ 6) (.leaf ⟨56,-4⟩ ⟨0,0⟩ ⟨21,-17⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨37,27⟩ ⟨0,0⟩ ⟨28,0⟩ 2) .skip)))) .skip)))) .skip))
private theorem c_0 : checkTwoVarTree true (262144) (655360) (262144) (131072) (917504) (458752) (131072) (65536) t_0 = true := by decide +kernel

def s3_tree_318 : TwoVarTree := t_0
theorem s3_cert_318 : checkTwoVarTree true (262144) (655360) (262144) (131072) (917504) (458752) (131072) (65536) s3_tree_318 = true := c_0

end DualSmale
