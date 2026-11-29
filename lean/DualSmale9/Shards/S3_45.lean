import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨96,6⟩ ⟨0,0⟩ ⟨59,-167⟩ 6) .skip) (.splitX2 (.leaf ⟨20,63⟩ ⟨0,0⟩ ⟨128,-4⟩ 6) .skip)) (.leaf ⟨7,34⟩ ⟨0,0⟩ ⟨76,14⟩ 5)) (.leaf ⟨17,42⟩ ⟨0,0⟩ ⟨116,-2⟩ 4)) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,32⟩ ⟨0,0⟩ ⟨72,-9⟩ 6) .skip) (.leaf ⟨17,64⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨10,19⟩ ⟨0,0⟩ ⟨52,-6⟩ 4)) (.leaf ⟨15,42⟩ ⟨0,0⟩ ⟨130,0⟩ 5)) .skip)) .skip) .skip) .skip)
private theorem c_0 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (720896) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨17,65⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leaf ⟨10,55⟩ ⟨0,0⟩ ⟨134,18⟩ 7) (.leaf ⟨8,55⟩ ⟨0,0⟩ ⟨132,18⟩ 7))) (.leaf ⟨20,39⟩ ⟨0,0⟩ ⟨124,-8⟩ 4)) (.leaf ⟨9,40⟩ ⟨0,0⟩ ⟨136,24⟩ 5)) .skip)
private theorem c_1 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (688128) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨5,20⟩ ⟨0,0⟩ ⟨52,4⟩ 6) (.leaf ⟨5,20⟩ ⟨0,0⟩ ⟨52,4⟩ 7)) (.splitX2 (.leaf ⟨17,15⟩ ⟨1,0⟩ ⟨174,-28⟩ 6) (.splitX3 (.leaf ⟨15,17⟩ ⟨1,0⟩ ⟨160,-6⟩ 3) (.leaf ⟨15,19⟩ ⟨1,0⟩ ⟨188,-4⟩ 3)))) (.leaf ⟨4,39⟩ ⟨0,0⟩ ⟨114,22⟩ 4)) (.leaf ⟨9,24⟩ ⟨0,0⟩ ⟨104,16⟩ 5)) .skip)
private theorem c_2 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (688128) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (802816) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (835584) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (688128) (819200) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (753664) (819200) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (720896) (819200) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (720896) (819200) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (720896) (819200) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_0 t_9
private theorem c_10 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (720896) (819200) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (720896) (884736) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (720896) (851968) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_10 c_11

def s3_tree_45 : TwoVarTree := t_12
theorem s3_cert_45 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (720896) (851968) (65536) (65536) s3_tree_45 = true := c_12

end DualSmale
