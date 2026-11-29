import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨96,6⟩ ⟨59,-167⟩ ⟨0,0⟩ 6) (.leaf ⟨80,-8⟩ ⟨57,-156⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨20,63⟩ ⟨128,-4⟩ ⟨0,0⟩ 6) (.leaf ⟨80,2⟩ ⟨78,-155⟩ ⟨0,0⟩ 2))) (.leaf ⟨7,34⟩ ⟨76,14⟩ ⟨0,0⟩ 5)) (.leaf ⟨17,42⟩ ⟨116,-2⟩ ⟨0,0⟩ 4)) (.leaf ⟨24,43⟩ ⟨136,-6⟩ ⟨0,0⟩ 3))
private theorem c_0 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-983040) (32768) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨15,32⟩ ⟨72,-9⟩ ⟨0,0⟩ 6) (.leaf ⟨80,2⟩ ⟨81,-163⟩ ⟨0,0⟩ 2)) (.leaf ⟨17,64⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨10,19⟩ ⟨52,-6⟩ ⟨0,0⟩ 4)) (.leaf ⟨17,31⟩ ⟨102,-14⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,40⟩ ⟨130,20⟩ ⟨0,0⟩ 3))
private theorem c_1 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-983040) (98304) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-983040) (65536) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (688128) (835584) (32768) (16384) (-983040) (65536) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (688128) (819200) (32768) (32768) (-983040) (65536) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (753664) (819200) (32768) (32768) (-983040) (65536) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-983040) (65536) (65536) (65536) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)
private theorem c_7 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-851968) (65536) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-917504) (65536) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨17,65⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨10,55⟩ ⟨134,18⟩ ⟨0,0⟩ 7) (.leaf ⟨18,17⟩ ⟨180,-22⟩ ⟨1,0⟩ 5))) (.leaf ⟨20,39⟩ ⟨124,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,40⟩ ⟨136,24⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨22,41⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,12⟩ ⟨56,-2⟩ ⟨0,0⟩ 2)))
private theorem c_9 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-983040) (163840) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨5,20⟩ ⟨52,4⟩ ⟨0,0⟩ 6) (.leaf ⟨11,40⟩ ⟨110,12⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨17,15⟩ ⟨174,-28⟩ ⟨1,0⟩ 6) (.splitX2 (.leaf ⟨15,17⟩ ⟨160,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨15,19⟩ ⟨188,-4⟩ ⟨1,0⟩ 3)))) (.leaf ⟨4,39⟩ ⟨114,22⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,24⟩ ⟨104,16⟩ ⟨0,0⟩ 5))
private theorem c_10 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-1015808) (229376) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.leaf ⟨5,41⟩ ⟨124,40⟩ ⟨0,0⟩ 3) (.leaf ⟨14,23⟩ ⟨116,-8⟩ ⟨0,0⟩ 2))
private theorem c_11 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-950272) (229376) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-983040) (229376) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (688128) (802816) (32768) (16384) (-983040) (196608) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (688128) (835584) (32768) (16384) (-983040) (196608) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (688128) (819200) (32768) (32768) (-983040) (196608) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (753664) (819200) (32768) (32768) (-983040) (196608) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-983040) (196608) (65536) (65536) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) .skip)
private theorem c_18 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-851968) (196608) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-917504) (196608) (131072) (65536) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_8 t_19
private theorem c_20 : checkTwoVarTree true (720896) (819200) (65536) (32768) (-917504) (131072) (131072) (131072) t_20 = true := combine_splitY3 (by decide) c_8 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (720896) (884736) (65536) (32768) (-917504) (131072) (131072) (131072) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-917504) (131072) (131072) (131072) t_22 = true := combine_splitY2 (by decide) c_20 c_21

def s3_tree_231 : TwoVarTree := t_22
theorem s3_cert_231 : checkTwoVarTree true (720896) (851968) (65536) (65536) (-917504) (131072) (131072) (131072) s3_tree_231 = true := c_22

end DualSmale
