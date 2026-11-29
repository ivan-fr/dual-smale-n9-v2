import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip)) .skip)) .skip)) .skip)
private theorem c_0 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (655360) (-851968) (131072) (65536) t_0 = true := by decide +kernel

def s2_tree_38 : TwoVarTree := t_0
theorem s2_cert_38 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (655360) (-851968) (131072) (65536) s2_tree_38 = true := c_0

end DualSmale
