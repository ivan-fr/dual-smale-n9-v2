import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨68,-4⟩ ⟨11,-9⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨27,20⟩ ⟨16,0⟩ ⟨0,0⟩ 7) (.leaf ⟨88,-8⟩ ⟨19,-15⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨102,77⟩ ⟨102,0⟩ ⟨0,0⟩ 5) (.leaf ⟨13,9⟩ ⟨200,0⟩ ⟨0,0⟩ 2))))) .skip))
private theorem c_0 : checkTwoVarTree true (917504) (589824) (131072) (65536) (262144) (655360) (262144) (131072) t_0 = true := by decide +kernel

def s3_tree_360 : TwoVarTree := t_0
theorem s3_cert_360 : checkTwoVarTree true (917504) (589824) (131072) (65536) (262144) (655360) (262144) (131072) s3_tree_360 = true := c_0

end DualSmale
