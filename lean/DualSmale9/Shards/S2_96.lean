import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨162,-26⟩ ⟨0,0⟩ ⟨-1,0⟩ 4))) (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨160,-32⟩ ⟨0,0⟩ ⟨-1,0⟩ 6) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨164,-28⟩ ⟨0,0⟩ ⟨-1,0⟩ 2) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨-5,-27⟩ ⟨0,0⟩ 2)))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨168,-6⟩ ⟨0,0⟩ ⟨-1,0⟩ 3) (.splitY2 .skip (.leaf ⟨172,18⟩ ⟨0,0⟩ ⟨-1,0⟩ 3)))))))
private theorem c_0 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-983040) (-196608) (65536) (65536) t_0 = true := by decide +kernel

def s2_tree_96 : TwoVarTree := t_0
theorem s2_cert_96 : checkTwoVarTree false (131072) (851968) (131072) (65536) (-983040) (-196608) (65536) (65536) s2_tree_96 = true := c_0

end DualSmale
