import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-753664) (819200) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨88,24⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨54,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitX2 (.leaf ⟨88,20⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨56,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 4) .skip))) .skip) .skip)
private theorem c_1 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-688128) (819200) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-20⟩ ⟨64,2⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨24,-39⟩ ⟨136,2⟩ 3) .skip)) .skip)
private theorem c_2 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-704512) (802816) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨33,-38⟩ ⟨112,36⟩ 3) (.leaf ⟨0,0⟩ ⟨24,-31⟩ ⟨80,20⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨17,-41⟩ ⟨126,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨29,-42⟩ ⟨130,16⟩ 4))) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨10,-19⟩ ⟨52,0⟩ 3) (.leaf ⟨0,0⟩ ⟨12,-61⟩ ⟨128,-24⟩ 4)) (.leaf ⟨0,0⟩ ⟨9,-20⟩ ⟨62,-6⟩ 6)) (.leafQ3 7)))
private theorem c_3 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-671744) (802816) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-688128) (802816) (32768) (16384) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-688128) (802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-688128) (802816) (32768) (16384) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-688128) (835584) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-688128) (819200) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-688128) (819200) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .splitX3 t_0 t_9
private theorem c_10 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-720896) (819200) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-720896) (819200) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-720896) (819200) (65536) (32768) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-753664) (819200) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leafQ3 6) (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨26,-53⟩ ⟨144,-6⟩ 2) (.leaf ⟨0,0⟩ ⟨80,-4⟩ ⟨83,152⟩ 3)) (.leaf ⟨0,0⟩ ⟨72,-2⟩ ⟨107,171⟩ 4)) (.leafQ3 3)) (.splitX2 (.leafQ3 6) (.leafQ3 2)))) .skip) .skip)
private theorem c_14 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-688128) (819200) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 5)) .skip) .skip)
private theorem c_15 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-688128) (819200) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-688128) (819200) (32768) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-720896) (819200) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-720896) (819200) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-720896) (819200) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (819200) (65536) (32768) t_20 = true := combine_splitY2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (884736) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (851968) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_20 c_21

def s3_tree_2 : TwoVarTree := t_22
theorem s3_cert_2 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-720896) (851968) (65536) (65536) s3_tree_2 = true := c_22

end DualSmale
