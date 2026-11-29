import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨5,6⟩ ⟨136,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY2 (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip) .skip))
private theorem c_0 : checkTwoVarTree true (720896) (819200) (65536) (32768) (131072) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.leaf ⟨10,11⟩ ⟨200,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (688128) (802816) (32768) (16384) (65536) (950272) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨112,-24⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,-36⟩ ⟨3,-3⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,-36⟩ ⟨3,-3⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨160,-24⟩ ⟨7,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨184,-32⟩ ⟨7,-6⟩ 4)) (.leaf ⟨0,0⟩ ⟨96,-56⟩ ⟨3,-5⟩ 5)))
private theorem c_2 : checkTwoVarTree true (688128) (802816) (32768) (16384) (65536) (1015808) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (688128) (802816) (32768) (16384) (65536) (983040) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (688128) (835584) (32768) (16384) (65536) (983040) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (688128) (819200) (32768) (32768) (65536) (983040) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (753664) (819200) (32768) (32768) (65536) (983040) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (720896) (819200) (65536) (32768) (65536) (983040) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX3 (.leaf ⟨10,11⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨6,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_8 : checkTwoVarTree true (688128) (802816) (32768) (16384) (196608) (950272) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-8⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨13,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨13,-8⟩ 5))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 4))) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨9,-6⟩ 3))
private theorem c_9 : checkTwoVarTree true (688128) (802816) (32768) (16384) (163840) (1015808) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨14,-7⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨14,-7⟩ 3)) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-7⟩ 3))
private theorem c_10 : checkTwoVarTree true (688128) (802816) (32768) (16384) (229376) (1015808) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (688128) (802816) (32768) (16384) (196608) (1015808) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_8 t_11
private theorem c_12 : checkTwoVarTree true (688128) (802816) (32768) (16384) (196608) (983040) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_8 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (688128) (835584) (32768) (16384) (196608) (983040) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (688128) (819200) (32768) (32768) (196608) (983040) (65536) (65536) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (753664) (819200) (32768) (32768) (196608) (983040) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (720896) (819200) (65536) (32768) (196608) (983040) (65536) (65536) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_7 t_16
private theorem c_17 : checkTwoVarTree true (720896) (819200) (65536) (32768) (131072) (983040) (131072) (65536) t_17 = true := combine_splitX3 (by decide) c_7 c_16
private def t_18 : TwoVarTree := .splitY3 t_0 t_17
private theorem c_18 : checkTwoVarTree true (720896) (819200) (65536) (32768) (131072) (917504) (131072) (131072) t_18 = true := combine_splitY3 (by decide) c_0 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (720896) (884736) (65536) (32768) (131072) (917504) (131072) (131072) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (720896) (851968) (65536) (65536) (131072) (917504) (131072) (131072) t_20 = true := combine_splitY2 (by decide) c_18 c_19

def s3_tree_368 : TwoVarTree := t_20
theorem s3_cert_368 : checkTwoVarTree true (720896) (851968) (65536) (65536) (131072) (917504) (131072) (131072) s3_tree_368 = true := c_20

end DualSmale
