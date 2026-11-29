import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (393216) (-983040) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip))
private theorem c_1 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (327680) (-851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) .skip) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,15⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))) .skip))
private theorem c_2 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (458752) (-851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (393216) (-851968) (131072) (65536) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (393216) (-917504) (131072) (131072) t_4 = true := combine_splitY3 (by decide) c_0 c_3

def s2_tree_30 : TwoVarTree := t_4
theorem s2_cert_30 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (393216) (-917504) (131072) (131072) s2_tree_30 = true := c_4

end DualSmale
