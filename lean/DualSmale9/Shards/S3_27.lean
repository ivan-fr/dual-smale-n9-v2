import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip)) .skip)) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) .skip)) .skip)) .skip)) .skip))
private theorem c_0 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (131072) (983040) (131072) (65536) t_0 = true := by decide +kernel

def s3_tree_27 : TwoVarTree := t_0
theorem s3_cert_27 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (131072) (983040) (131072) (65536) s3_tree_27 = true := c_0

end DualSmale
