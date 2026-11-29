import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 8)) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-720896) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip)) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.leafQ3 4) (.splitX3 .skip (.leafQ3 4)))))) .skip))
private theorem c_1 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-720896) (622592) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-720896) (589824) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_3 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-589824) (589824) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-655360) (589824) (131072) (65536) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (-655360) (589824) (131072) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-655360) (589824) (131072) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip)) .skip)) .skip)
private theorem c_7 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-720896) (720896) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_8 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-589824) (688128) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 5)) .skip) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 6))) .skip))
private theorem c_9 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-589824) (753664) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-589824) (720896) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX3 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (-655360) (720896) (131072) (65536) t_11 = true := combine_splitX3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (-655360) (720896) (131072) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-655360) (720896) (131072) (65536) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_6 t_13
private theorem c_14 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-655360) (655360) (131072) (131072) t_14 = true := combine_splitY3 (by decide) c_6 c_13

def s3_tree_87 : TwoVarTree := t_14
theorem s3_cert_87 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (-655360) (655360) (131072) (131072) s3_tree_87 = true := c_14

end DualSmale
