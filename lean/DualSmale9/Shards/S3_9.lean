import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 4))) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 5)) .skip)))
private theorem c_0 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-458752) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leafQ3 5)))) .skip)))
private theorem c_1 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-327680) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-393216) (851968) (131072) (65536) t_2 = true := combine_splitX3 (by decide) c_0 c_1

def s3_tree_9 : TwoVarTree := t_2
theorem s3_cert_9 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (-393216) (851968) (131072) (65536) s3_tree_9 = true := c_2

end DualSmale
