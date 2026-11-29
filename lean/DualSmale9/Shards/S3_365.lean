import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (851968) (131072) (65536) (131072) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (589824) (819200) (65536) (32768) (393216) (589824) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨17,25⟩ ⟨94,0⟩ ⟨0,0⟩ 2) (.leaf ⟨17,26⟩ ⟨108,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨19,25⟩ ⟨88,0⟩ ⟨0,0⟩ 1))
private theorem c_2 : checkTwoVarTree true (589824) (819200) (65536) (32768) (327680) (720896) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨34,49⟩ ⟨136,-4⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨17,25⟩ ⟨104,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨17,25⟩ ⟨118,0⟩ ⟨0,0⟩ 2) (.leaf ⟨18,25⟩ ⟨110,0⟩ ⟨0,0⟩ 1)))) (.splitY3 (.leaf ⟨31,46⟩ ⟨142,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨17,26⟩ ⟨116,0⟩ ⟨0,0⟩ 1) (.leaf ⟨17,26⟩ ⟨124,0⟩ ⟨0,0⟩ 2))))
private theorem c_3 : checkTwoVarTree true (557056) (819200) (32768) (32768) (458752) (720896) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨17,24⟩ ⟨56,2⟩ ⟨0,0⟩ 1) (.leaf ⟨19,24⟩ ⟨104,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨19,26⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_4 : checkTwoVarTree true (622592) (819200) (32768) (32768) (458752) (720896) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (589824) (819200) (65536) (32768) (458752) (720896) (65536) (65536) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (589824) (819200) (65536) (32768) (393216) (720896) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (589824) (819200) (65536) (32768) (393216) (655360) (131072) (131072) t_7 = true := combine_splitY3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,9⟩ ⟨200,0⟩ ⟨0,0⟩ 1)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨17,27⟩ ⟨96,0⟩ ⟨0,0⟩ 1) (.leaf ⟨8,13⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨8,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_8 : checkTwoVarTree true (589824) (884736) (65536) (32768) (393216) (655360) (131072) (131072) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (589824) (851968) (65536) (65536) (393216) (655360) (131072) (131072) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 .skip (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨136,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.splitY2 (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip) .skip))) .skip)
private theorem c_10 : checkTwoVarTree true (720896) (851968) (65536) (65536) (393216) (655360) (131072) (131072) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (655360) (851968) (131072) (65536) (393216) (655360) (131072) (131072) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_0 t_11
private theorem c_12 : checkTwoVarTree true (655360) (851968) (131072) (65536) (262144) (655360) (262144) (131072) t_12 = true := combine_splitX3 (by decide) c_0 c_11

def s3_tree_365 : TwoVarTree := t_12
theorem s3_cert_365 : checkTwoVarTree true (655360) (851968) (131072) (65536) (262144) (655360) (262144) (131072) s3_tree_365 = true := c_12

end DualSmale
