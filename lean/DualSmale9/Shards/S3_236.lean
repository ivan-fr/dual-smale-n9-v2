import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,14⟩ ⟨132,-4⟩ ⟨1,-1⟩ 3)))) .skip)))) .skip)))) .skip)))) .skip))
private theorem c_0 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-917504) (655360) (131072) (131072) t_0 = true := by decide +kernel

def s3_tree_236 : TwoVarTree := t_0
theorem s3_cert_236 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-917504) (655360) (131072) (131072) s3_tree_236 = true := c_0

end DualSmale
