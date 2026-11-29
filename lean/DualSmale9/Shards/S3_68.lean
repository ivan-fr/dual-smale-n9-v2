import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))))
private theorem c_0 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-917504) (327680) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨66,2⟩ ⟨0,0⟩ ⟨-1,1⟩ 2)) .skip) .skip)) (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨63,-1⟩ ⟨0,0⟩ ⟨-1,1⟩ 6))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))))) (.splitY3 (.splitX3 .skip (.leaf ⟨62,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 3)) .skip))))
private theorem c_1 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-917504) (458752) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-917504) (393216) (131072) (131072) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (-917504) (393216) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-917504) (393216) (131072) (131072) t_4 = true := combine_splitX2 (by decide) c_2 c_3

def s3_tree_68 : TwoVarTree := t_4
theorem s3_cert_68 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-917504) (393216) (131072) (131072) s3_tree_68 = true := c_4

end DualSmale
