import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,3⟩ ⟨118,-6⟩ ⟨1,-1⟩ 4))))))) .skip)))) .skip))
private theorem c_0 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-983040) (327680) (65536) (65536) t_0 = true := by decide +kernel

def s3_tree_199 : TwoVarTree := t_0
theorem s3_cert_199 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-983040) (327680) (65536) (65536) s3_tree_199 = true := c_0

end DualSmale
