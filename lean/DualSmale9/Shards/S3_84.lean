import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 7) .skip)) .skip)) .skip)) .skip)) .skip)) .skip)) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-917504) (655360) (131072) (131072) t_0 = true := by decide +kernel

def s3_tree_84 : TwoVarTree := t_0
theorem s3_cert_84 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-917504) (655360) (131072) (131072) s3_tree_84 = true := c_0

end DualSmale
