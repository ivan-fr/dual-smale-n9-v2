import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (786432) (655360) (262144) (131072) (655360) (131072) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_1 : checkTwoVarTree true (655360) (655360) (131072) (131072) (917504) (65536) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨212,-8⟩ ⟨0,0⟩ ⟨1,-1⟩ 2) (.leaf ⟨148,0⟩ ⟨2,-1⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨148,2⟩ ⟨1,-2⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_2 : checkTwoVarTree true (655360) (655360) (131072) (131072) (851968) (196608) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨200,-28⟩ ⟨0,0⟩ ⟨3,-2⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨200,-28⟩ ⟨0,0⟩ ⟨3,-2⟩ 2) .skip) (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) .skip))))
private theorem c_3 : checkTwoVarTree true (655360) (655360) (131072) (131072) (983040) (196608) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (655360) (655360) (131072) (131072) (917504) (196608) (131072) (65536) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (655360) (655360) (131072) (131072) (917504) (131072) (131072) (131072) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨176,0⟩ ⟨13,-9⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨160,0⟩ ⟨13,-9⟩ ⟨0,0⟩ 3)) (.splitY3 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨13,-8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨105,-73⟩ ⟨0,0⟩ 2) .skip) .skip))) .skip)))) .skip)
private theorem c_6 : checkTwoVarTree true (917504) (589824) (131072) (65536) (917504) (131072) (131072) (131072) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨64,0⟩ ⟨49,-41⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 6)) .skip) (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.splitY3 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 1) .skip)) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 4) .skip)) .skip)) .skip))) .skip) .skip)
private theorem c_7 : checkTwoVarTree true (917504) (720896) (131072) (65536) (917504) (131072) (131072) (131072) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (917504) (655360) (131072) (131072) (917504) (131072) (131072) (131072) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (786432) (655360) (262144) (131072) (917504) (131072) (131072) (131072) t_9 = true := combine_splitX2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX3 t_0 t_9
private theorem c_10 : checkTwoVarTree true (786432) (655360) (262144) (131072) (786432) (131072) (262144) (131072) t_10 = true := combine_splitX3 (by decide) c_0 c_9

def s3_tree_321 : TwoVarTree := t_10
theorem s3_cert_321 : checkTwoVarTree true (786432) (655360) (262144) (131072) (786432) (131072) (262144) (131072) s3_tree_321 = true := c_10

end DualSmale
