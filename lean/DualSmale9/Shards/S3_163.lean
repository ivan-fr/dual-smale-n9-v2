import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (131072) (131072) (131072) (-131072) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (917504) (131072) (131072) (131072) (-131072) (851968) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨212,-20⟩ ⟨3,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 4) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 6) .skip))))))
private theorem c_2 : checkTwoVarTree true (917504) (131072) (131072) (131072) (-196608) (983040) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,-1⟩ 3) (.leaf ⟨32,1⟩ ⟨0,0⟩ ⟨0,-1⟩ 3))) .skip))))))
private theorem c_3 : checkTwoVarTree true (917504) (131072) (131072) (131072) (-65536) (983040) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (917504) (131072) (131072) (131072) (-131072) (983040) (131072) (65536) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (917504) (131072) (131072) (131072) (-131072) (917504) (131072) (131072) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-131072) (917504) (131072) (131072) t_6 = true := combine_splitX2 (by decide) c_0 c_5

def s3_tree_163 : TwoVarTree := t_6
theorem s3_cert_163 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-131072) (917504) (131072) (131072) s3_tree_163 = true := c_6

end DualSmale
