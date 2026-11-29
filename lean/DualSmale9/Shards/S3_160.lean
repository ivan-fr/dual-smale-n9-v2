import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (131072) (131072) (131072) (-393216) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨204,-40⟩ ⟨1,-1⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨192,-20⟩ ⟨7,-3⟩ ⟨0,0⟩ 4)))) (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 5)))
private theorem c_1 : checkTwoVarTree true (917504) (131072) (131072) (131072) (-393216) (851968) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) .skip) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY2 .skip (.splitX2 .skip .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,-1⟩ 3) .skip)))))))
private theorem c_2 : checkTwoVarTree true (917504) (131072) (131072) (131072) (-393216) (983040) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (917504) (131072) (131072) (131072) (-393216) (917504) (131072) (131072) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-393216) (917504) (131072) (131072) t_4 = true := combine_splitX2 (by decide) c_0 c_3

def s3_tree_160 : TwoVarTree := t_4
theorem s3_cert_160 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-393216) (917504) (131072) (131072) s3_tree_160 = true := c_4

end DualSmale
