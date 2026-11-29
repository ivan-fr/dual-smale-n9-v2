import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_0 : checkTwoVarTree true (655360) (655360) (131072) (131072) (655360) (327680) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (655360) (655360) (131072) (131072) (589824) (458752) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨148,0⟩ ⟨2,-1⟩ ⟨0,0⟩ 2))
private theorem c_2 : checkTwoVarTree true (655360) (589824) (131072) (65536) (720896) (458752) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨212,-12⟩ ⟨1,-1⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨46,0⟩ ⟨8,-13⟩ ⟨0,0⟩ 3))) (.leaf ⟨144,-4⟩ ⟨17,-24⟩ ⟨0,0⟩ 5)))
private theorem c_3 : checkTwoVarTree true (589824) (720896) (65536) (65536) (720896) (458752) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨64,0⟩ ⟨9,-11⟩ ⟨0,0⟩ 2) (.leaf ⟨32,0⟩ ⟨20,-25⟩ ⟨0,0⟩ 1))))
private theorem c_4 : checkTwoVarTree true (720896) (720896) (65536) (65536) (720896) (458752) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (655360) (720896) (131072) (65536) (720896) (458752) (65536) (65536) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (655360) (655360) (131072) (131072) (720896) (458752) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (655360) (655360) (131072) (131072) (655360) (458752) (131072) (65536) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitY3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (655360) (655360) (131072) (131072) (655360) (393216) (131072) (131072) t_8 = true := combine_splitY3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨176,0⟩ ⟨13,-9⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨160,0⟩ ⟨13,-9⟩ ⟨0,0⟩ 2))) .skip) (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨32,0⟩ ⟨25,-20⟩ ⟨0,0⟩ 1)) (.splitX3 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨49,-41⟩ ⟨0,0⟩ 2) .skip))) .skip) .skip))
private theorem c_9 : checkTwoVarTree true (917504) (655360) (131072) (131072) (655360) (393216) (131072) (131072) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (786432) (655360) (262144) (131072) (655360) (393216) (131072) (131072) t_10 = true := combine_splitX2 (by decide) c_8 c_9

def s3_tree_322 : TwoVarTree := t_10
theorem s3_cert_322 : checkTwoVarTree true (786432) (655360) (262144) (131072) (655360) (393216) (131072) (131072) s3_tree_322 = true := c_10

end DualSmale
