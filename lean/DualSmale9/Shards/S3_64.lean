import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨120,60⟩ ⟨0,0⟩ ⟨-1,1⟩ 2) (.leaf ⟨88,68⟩ ⟨0,-2⟩ ⟨-1,1⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 2) (.splitX3 .skip (.leaf ⟨56,58⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2))))) (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,1⟩ 6)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))))
private theorem c_0 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-983040) (163840) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨36,62⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2)) (.splitX3 .skip (.leaf ⟨38,62⟩ ⟨0,-2⟩ ⟨-1,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip))))
private theorem c_1 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-983040) (229376) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-983040) (196608) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨142,-90⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) .skip) .skip))) .skip)
private theorem c_3 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-983040) (196608) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-983040) (196608) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_2 c_3

def s3_tree_64 : TwoVarTree := t_4
theorem s3_cert_64 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-983040) (196608) (65536) (65536) s3_tree_64 = true := c_4

end DualSmale
