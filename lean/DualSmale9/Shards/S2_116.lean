import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 4))) (.splitY2 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 3) .skip))
private theorem c_0 : checkTwoVarTree false (688128) (819200) (32768) (32768) (-983040) (-229376) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX3 (.leafQ3 4) (.leafQ3 6)) (.splitX3 (.splitY3 (.leafQ3 4) (.splitX2 (.leafQ3 5) (.leaf ⟨8,67⟩ ⟨128,26⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨10,25⟩ ⟨44,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨19,35⟩ ⟨80,-8⟩ ⟨0,0⟩ 2)))) (.leaf ⟨96,0⟩ ⟨75,-155⟩ ⟨0,0⟩ 5)) .skip)
private theorem c_1 : checkTwoVarTree false (688128) (819200) (32768) (32768) (-983040) (-163840) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree false (688128) (819200) (32768) (32768) (-983040) (-196608) (65536) (65536) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree false (753664) (819200) (32768) (32768) (-983040) (-196608) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree false (720896) (819200) (65536) (32768) (-983040) (-196608) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨61,-113⟩ ⟨0,0⟩ 2) .skip)
private theorem c_5 : checkTwoVarTree false (720896) (819200) (65536) (32768) (-851968) (-196608) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (720896) (819200) (65536) (32768) (-917504) (-196608) (131072) (65536) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨24,93⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨104,16⟩ ⟨87,-172⟩ ⟨0,0⟩ 5)) (.leaf ⟨36,61⟩ ⟨144,-20⟩ ⟨0,0⟩ 5)) (.leaf ⟨80,-8⟩ ⟨60,-155⟩ ⟨0,0⟩ 3))
private theorem c_7 : checkTwoVarTree false (688128) (802816) (32768) (16384) (-983040) (-98304) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨48,2⟩ ⟨22,-77⟩ ⟨0,0⟩ 6) (.leaf ⟨24,2⟩ ⟨20,-39⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨22,31⟩ ⟨64,-18⟩ ⟨0,0⟩ 6) (.leaf ⟨80,2⟩ ⟨69,-140⟩ ⟨0,0⟩ 2))) (.leaf ⟨80,4⟩ ⟨66,-149⟩ ⟨0,0⟩ 5)) (.leaf ⟨17,46⟩ ⟨112,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨27,47⟩ ⟨128,-10⟩ ⟨0,0⟩ 3))
private theorem c_8 : checkTwoVarTree false (688128) (802816) (32768) (16384) (-983040) (-32768) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (688128) (802816) (32768) (16384) (-983040) (-65536) (65536) (65536) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree false (688128) (835584) (32768) (16384) (-983040) (-65536) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree false (688128) (819200) (32768) (32768) (-983040) (-65536) (65536) (65536) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree false (753664) (819200) (32768) (32768) (-983040) (-65536) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree false (720896) (819200) (65536) (32768) (-983040) (-65536) (65536) (65536) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)
private theorem c_14 : checkTwoVarTree false (720896) (819200) (65536) (32768) (-851968) (-65536) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree false (720896) (819200) (65536) (32768) (-917504) (-65536) (131072) (65536) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY3 t_6 t_15
private theorem c_16 : checkTwoVarTree false (720896) (819200) (65536) (32768) (-917504) (-131072) (131072) (131072) t_16 = true := combine_splitY3 (by decide) c_6 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree false (720896) (884736) (65536) (32768) (-917504) (-131072) (131072) (131072) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-917504) (-131072) (131072) (131072) t_18 = true := combine_splitY2 (by decide) c_16 c_17

def s2_tree_116 : TwoVarTree := t_18
theorem s2_cert_116 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-917504) (-131072) (131072) (131072) s2_tree_116 = true := c_18

end DualSmale
