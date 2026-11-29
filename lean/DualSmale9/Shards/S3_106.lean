import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4))) (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)) .skip)))) (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 3) .skip)) .skip)))
private theorem c_0 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-458752) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_1 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-327680) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4))) .skip))
private theorem c_2 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-327680) (884736) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-327680) (851968) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-393216) (851968) (131072) (65536) t_4 = true := combine_splitX3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (-393216) (851968) (131072) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-393216) (851968) (131072) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5

def s3_tree_106 : TwoVarTree := t_6
theorem s3_cert_106 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-393216) (851968) (131072) (65536) s3_tree_106 = true := c_6

end DualSmale
