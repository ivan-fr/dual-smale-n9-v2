import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.leaf ⟨45,20⟩ ⟨0,0⟩ ⟨0,16⟩ 4)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 .skip (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip)) .skip)))
private theorem c_0 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (655360) (-720896) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,12⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,21⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip)))
private theorem c_1 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (655360) (-589824) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (655360) (-655360) (131072) (131072) t_2 = true := combine_splitY3 (by decide) c_0 c_1

def s2_tree_44 : TwoVarTree := t_2
theorem s2_cert_44 : checkTwoVarTree false (-655360) (393216) (131072) (131072) (655360) (-655360) (131072) (131072) s2_tree_44 = true := c_2

end DualSmale
