import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨79,-101⟩ ⟨0,0⟩ 3))))
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨64,0⟩ ⟨99,-149⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨128,0⟩ ⟨49,-118⟩ ⟨0,0⟩ 3) (.leaf ⟨14,21⟩ ⟨96,4⟩ ⟨0,0⟩ 4)))))
private theorem c_1 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-589824) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨24,65⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨26,89⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨26,45⟩ ⟨128,-16⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨56,-115⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨52,-117⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨17,38⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨8,16⟩ ⟨212,40⟩ ⟨0,-1⟩ 4)) (.leaf ⟨11,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_2 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-589824) (589824) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨15,22⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨10,19⟩ ⟨76,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨13,22⟩ ⟨158,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,11⟩ ⟨96,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨7,11⟩ ⟨96,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_3 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-589824) (589824) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-589824) (589824) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-589824) (589824) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨65,-111⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨21,22⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨4,5⟩ ⟨45,4⟩ ⟨0,0⟩ 5) (.leaf ⟨21,22⟩ ⟨128,0⟩ ⟨0,0⟩ 1)))) (.leaf ⟨128,0⟩ ⟨73,-105⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.leaf ⟨10,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_6 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-589824) (589824) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-589824) (589824) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-589824) (589824) (65536) (65536) t_8 = true := combine_splitY2 (by decide) c_0 c_7

def s3_tree_262 : TwoVarTree := t_8
theorem s3_cert_262 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-589824) (589824) (65536) (65536) s3_tree_262 = true := c_8

end DualSmale
