import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-753664) (819200) (32768) (32768) (-983040) (327680) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨112,-16⟩ ⟨10,-9⟩ 4) (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨104,-2⟩ ⟨17,-20⟩ 3)) (.leaf ⟨0,0⟩ ⟨158,0⟩ ⟨33,-33⟩ 5))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 8) (.splitY2 (.leaf ⟨0,0⟩ ⟨102,0⟩ ⟨11,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨148,-16⟩ ⟨11,-9⟩ 3))))
private theorem c_1 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (-983040) (294912) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨76,0⟩ ⟨28,-15⟩ 2) (.leaf ⟨0,0⟩ ⟨66,0⟩ ⟨18,-11⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨13,-8⟩ 5)))
private theorem c_2 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (-983040) (360448) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (-983040) (327680) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (-688128) (835584) (32768) (16384) (-983040) (327680) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (-983040) (327680) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-983040) (327680) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) .skip))
private theorem c_7 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-851968) (327680) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-917504) (327680) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3)) .skip)) (.splitX3 .skip (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨132,0⟩ ⟨87,-38⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨119,-46⟩ 4)) .skip))))
private theorem c_9 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-983040) (458752) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨7,-3⟩ 1)) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-4⟩ ⟨6,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 2))) .skip))
private theorem c_10 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-851968) (458752) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-917504) (458752) (131072) (65536) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (-917504) (393216) (131072) (131072) t_12 = true := combine_splitY3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (-720896) (884736) (65536) (32768) (-917504) (393216) (131072) (131072) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (-917504) (393216) (131072) (131072) t_14 = true := combine_splitY2 (by decide) c_12 c_13

def s3_tree_53 : TwoVarTree := t_14
theorem s3_cert_53 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (-917504) (393216) (131072) (131072) s3_tree_53 = true := c_14

end DualSmale
