import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 6) (.splitY3 .skip (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))) .skip)
private theorem c_0 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (-262144) (655360) (262144) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) .skip)) .skip)
private theorem c_1 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (-262144) (655360) (262144) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (-262144) (655360) (262144) (131072) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-393216) (589824) (131072) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_4 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-458752) (688128) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_5 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-458752) (753664) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitX3 (.leafQ3 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_6 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-458752) (753664) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,3⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_7 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-458752) (753664) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-458752) (753664) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_9 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-458752) (753664) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-458752) (753664) (65536) (32768) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-458752) (753664) (65536) (32768) t_11 = true := combine_splitY2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-458752) (720896) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-327680) (720896) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-393216) (720896) (131072) (65536) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_3 t_14
private theorem c_15 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-393216) (655360) (131072) (131072) t_15 = true := combine_splitY3 (by decide) c_3 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-131072) (655360) (131072) (131072) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-262144) (655360) (262144) (131072) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_2 t_17
private theorem c_18 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-262144) (655360) (262144) (131072) t_18 = true := combine_splitX2 (by decide) c_2 c_17

def s3_tree_98 : TwoVarTree := t_18
theorem s3_cert_98 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (-262144) (655360) (262144) (131072) s3_tree_98 = true := c_18

end DualSmale
