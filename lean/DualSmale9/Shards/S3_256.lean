import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨11,19⟩ ⟨218,22⟩ ⟨3,-7⟩ 4)) .skip)))) .skip)))) .skip)))) .skip))
private theorem c_0 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-655360) (917504) (131072) (131072) t_0 = true := by decide +kernel

def s3_tree_256 : TwoVarTree := t_0
theorem s3_cert_256 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-655360) (917504) (131072) (131072) s3_tree_256 = true := c_0

end DualSmale
