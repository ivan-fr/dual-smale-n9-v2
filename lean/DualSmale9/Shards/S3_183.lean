import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (-917504) (131072) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-983040) (65536) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-983040) (65536) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨128,0⟩ ⟨13,-48⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨15,-47⟩ ⟨0,0⟩ 3))))))
private theorem c_3 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-983040) (32768) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨13,-47⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨96,0⟩ ⟨15,-56⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨8,-23⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨96,4⟩ ⟨18,-55⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨52,0⟩ ⟨8,-33⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨25,-74⟩ ⟨0,0⟩ 5))))))))
private theorem c_4 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-983040) (98304) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-983040) (65536) (65536) (65536) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-983040) (65536) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-983040) (65536) (65536) (65536) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_8 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-851968) (65536) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-917504) (65536) (131072) (65536) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨112,-2⟩ ⟨15,-71⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨57,-1⟩ ⟨9,-35⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨25,-79⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨106,2⟩ ⟨25,-78⟩ ⟨0,0⟩ 3))))))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX3 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨26,-77⟩ ⟨0,0⟩ 5)))) .skip)))))))
private theorem c_10 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-983040) (196608) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))))
private theorem c_11 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-851968) (196608) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-917504) (196608) (131072) (65536) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-917504) (131072) (131072) (131072) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX2 t_0 t_13
private theorem c_14 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-917504) (131072) (131072) (131072) t_14 = true := combine_splitX2 (by decide) c_0 c_13

def s3_tree_183 : TwoVarTree := t_14
theorem s3_cert_183 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-917504) (131072) (131072) (131072) s3_tree_183 = true := c_14

end DualSmale
