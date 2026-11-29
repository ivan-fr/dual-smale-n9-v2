import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_0 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-655360) (327680) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨17,43⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨15,25⟩ ⟨218,18⟩ ⟨1,-1⟩ 3) (.leaf ⟨10,39⟩ ⟨148,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨196,8⟩ ⟨0,-1⟩ 8) (.leaf ⟨0,0⟩ ⟨212,46⟩ ⟨0,-1⟩ 3)) (.leaf ⟨8,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree true (557056) (819200) (32768) (32768) (-720896) (458752) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨7,11⟩ ⟨100,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_2 : checkTwoVarTree true (622592) (819200) (32768) (32768) (-720896) (458752) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-720896) (458752) (65536) (65536) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-589824) (458752) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-655360) (458752) (131072) (65536) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_0 t_5
private theorem c_6 : checkTwoVarTree true (589824) (819200) (65536) (32768) (-655360) (393216) (131072) (131072) t_6 = true := combine_splitY3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨1,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)) .skip))
private theorem c_7 : checkTwoVarTree true (589824) (884736) (65536) (32768) (-655360) (393216) (131072) (131072) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (589824) (851968) (65536) (65536) (-655360) (393216) (131072) (131072) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip) .skip)) .skip)
private theorem c_9 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-655360) (393216) (131072) (131072) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-655360) (393216) (131072) (131072) t_10 = true := combine_splitX2 (by decide) c_8 c_9

def s3_tree_235 : TwoVarTree := t_10
theorem s3_cert_235 : checkTwoVarTree true (655360) (851968) (131072) (65536) (-655360) (393216) (131072) (131072) s3_tree_235 = true := c_10

end DualSmale
