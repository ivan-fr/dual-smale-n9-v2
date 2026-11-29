import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_0 : checkTwoVarTree false (393216) (851968) (131072) (65536) (-851968) (-196608) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨-3,-128⟩ ⟨0,0⟩ 4) (.leaf ⟨8,79⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 (.leaf ⟨3,50⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.leaf ⟨2,29⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) (.splitY2 (.splitX2 (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_1 : checkTwoVarTree false (393216) (983040) (131072) (65536) (-851968) (-196608) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-196608) (65536) (65536) t_2 = true := combine_splitY2 (by decide) c_0 c_1

def s2_tree_106 : TwoVarTree := t_2
theorem s2_cert_106 : checkTwoVarTree false (393216) (917504) (131072) (131072) (-851968) (-196608) (65536) (65536) s2_tree_106 = true := c_2

end DualSmale
