import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.leaf ⟨64,0⟩ ⟨31,-56⟩ ⟨0,0⟩ 2) .skip)
private theorem c_0 : checkTwoVarTree true (720896) (819200) (65536) (32768) (589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨56,-115⟩ ⟨0,0⟩ 6)
private theorem c_1 : checkTwoVarTree true (688128) (802816) (32768) (16384) (720896) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX2 (.leaf ⟨62,73⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX2 (.leaf ⟨41,49⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨41,49⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))))))
private theorem c_2 : checkTwoVarTree true (688128) (802816) (32768) (16384) (720896) (622592) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (688128) (802816) (32768) (16384) (720896) (589824) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (688128) (835584) (32768) (16384) (720896) (589824) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (688128) (819200) (32768) (32768) (720896) (589824) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (753664) (819200) (32768) (32768) (720896) (589824) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (720896) (819200) (65536) (32768) (720896) (589824) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (720896) (819200) (65536) (32768) (655360) (589824) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 4)))))) .skip) .skip)
private theorem c_9 : checkTwoVarTree true (720896) (819200) (65536) (32768) (589824) (720896) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,6⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨21,24⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))) .skip)
private theorem c_10 : checkTwoVarTree true (688128) (819200) (32768) (32768) (688128) (688128) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 5) .skip) (.splitY2 (.splitX2 (.leaf ⟨37,44⟩ ⟨128,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨5,6⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_11 : checkTwoVarTree true (688128) (819200) (32768) (32768) (753664) (671744) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip)))
private theorem c_12 : checkTwoVarTree true (688128) (819200) (32768) (32768) (753664) (704512) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (688128) (819200) (32768) (32768) (753664) (688128) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX3 t_10 t_13
private theorem c_14 : checkTwoVarTree true (688128) (819200) (32768) (32768) (720896) (688128) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (753664) (819200) (32768) (32768) (720896) (688128) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (720896) (819200) (65536) (32768) (720896) (688128) (65536) (32768) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.leaf ⟨5,6⟩ ⟨96,0⟩ ⟨0,0⟩ 7) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip))) .skip)
private theorem c_17 : checkTwoVarTree true (720896) (819200) (65536) (32768) (688128) (737280) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 3) .skip))) .skip)
private theorem c_18 : checkTwoVarTree true (720896) (819200) (65536) (32768) (688128) (770048) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (720896) (819200) (65536) (32768) (688128) (753664) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitY2 (.leafQ3 5) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip)) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip) .skip) .skip))
private theorem c_20 : checkTwoVarTree true (720896) (819200) (65536) (32768) (753664) (753664) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (720896) (819200) (65536) (32768) (720896) (753664) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_16 t_21
private theorem c_22 : checkTwoVarTree true (720896) (819200) (65536) (32768) (720896) (720896) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitX3 t_9 t_22
private theorem c_23 : checkTwoVarTree true (720896) (819200) (65536) (32768) (655360) (720896) (131072) (65536) t_23 = true := combine_splitX3 (by decide) c_9 c_22
private def t_24 : TwoVarTree := .splitY3 t_8 t_23
private theorem c_24 : checkTwoVarTree true (720896) (819200) (65536) (32768) (655360) (655360) (131072) (131072) t_24 = true := combine_splitY3 (by decide) c_8 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (720896) (884736) (65536) (32768) (655360) (655360) (131072) (131072) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (720896) (851968) (65536) (65536) (655360) (655360) (131072) (131072) t_26 = true := combine_splitY2 (by decide) c_24 c_25

def s3_tree_394 : TwoVarTree := t_26
theorem s3_cert_394 : checkTwoVarTree true (720896) (851968) (65536) (65536) (655360) (655360) (131072) (131072) s3_tree_394 = true := c_26

end DualSmale
