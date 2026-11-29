import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨8,-29⟩ ⟨0,0⟩ 5)))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))))))) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))
private theorem c_0 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-196608) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨15,-47⟩ ⟨0,0⟩ 4)))))))) (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_1 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-65536) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-131072) (131072) (131072) t_2 = true := combine_splitY3 (by decide) c_0 c_1

def s2_tree_95 : TwoVarTree := t_2
theorem s2_cert_95 : checkTwoVarTree false (262144) (655360) (262144) (131072) (-917504) (-131072) (131072) (131072) s2_tree_95 = true := c_2

end DualSmale
