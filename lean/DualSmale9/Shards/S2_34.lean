import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (720896) (-884736) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨80,-4⟩ ⟨0,0⟩ ⟨66,149⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨22,-31⟩ ⟨0,0⟩ ⟨64,18⟩ 6) .skip) (.splitX2 (.leaf ⟨48,-2⟩ ⟨0,0⟩ ⟨22,77⟩ 6) .skip))) (.leaf ⟨80,-4⟩ ⟨0,0⟩ ⟨67,170⟩ 5)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨104,-16⟩ ⟨0,0⟩ ⟨87,172⟩ 5) (.leaf ⟨24,-93⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨80,-8⟩ ⟨0,0⟩ ⟨70,149⟩ 5)) .skip))) .skip) .skip)
private theorem c_1 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (720896) (-819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (688128) (-835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨126,8⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨104,12⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨110,12⟩ ⟨0,0⟩ 4))) (.leaf ⟨8,-67⟩ ⟨0,0⟩ ⟨128,-26⟩ 3)) (.splitX3 (.leaf ⟨21,-95⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨36,-67⟩ ⟨0,0⟩ ⟨144,16⟩ 3))) (.splitX3 (.leaf ⟨22,-95⟩ ⟨0,0⟩ ⟨128,0⟩ 7) .skip))
private theorem c_3 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (688128) (-802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨21,-95⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨12,-33⟩ ⟨0,0⟩ ⟨64,6⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨96,-8⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,-33⟩ ⟨0,0⟩ ⟨64,0⟩ 3))) (.splitX3 (.splitY3 .skip (.leaf ⟨14,-45⟩ ⟨0,0⟩ ⟨64,2⟩ 4)) .skip))
private theorem c_4 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (688128) (-802816) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (688128) (-802816) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (688128) (-802816) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (688128) (-802816) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨96,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨96,52⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,125⟩ 3) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,125⟩ 3) .skip)))
private theorem c_8 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (688128) (-802816) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,125⟩ 3) (.leaf ⟨44,-65⟩ ⟨0,0⟩ ⟨126,28⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,125⟩ 3) (.leaf ⟨48,-65⟩ ⟨0,0⟩ ⟨126,30⟩ 3))))
private theorem c_9 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (688128) (-802816) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (688128) (-802816) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (688128) (-802816) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (688128) (-802816) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_7 t_12
private theorem c_13 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (688128) (-802816) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := .splitY3 t_2 t_13
private theorem c_14 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (688128) (-819200) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_2 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (753664) (-819200) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (720896) (-819200) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (720896) (-819200) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (720896) (-819200) (65536) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_1 t_18
private theorem c_19 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (720896) (-819200) (65536) (32768) t_19 = true := combine_splitY2 (by decide) c_1 c_18
private def t_20 : TwoVarTree := .splitY3 t_0 t_19
private theorem c_20 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (720896) (-851968) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_0 c_19

def s2_tree_34 : TwoVarTree := t_20
theorem s2_cert_34 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (720896) (-851968) (65536) (65536) s2_tree_34 = true := c_20

end DualSmale
