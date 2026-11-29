import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨43,55⟩ ⟨0,0⟩ ⟨132,-28⟩ 3) (.leaf ⟨16,29⟩ ⟨0,0⟩ ⟨72,-4⟩ 3)) (.splitY3 (.leaf ⟨14,55⟩ ⟨0,0⟩ ⟨128,44⟩ 3) (.leafQ3 5))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨60,-113⟩ 3) .skip))
private theorem c_0 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (688128) (671744) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨29,56⟩ ⟨0,0⟩ ⟨144,0⟩ 3) (.leaf ⟨24,43⟩ ⟨0,0⟩ ⟨128,4⟩ 5)) (.splitY3 (.leaf ⟨21,40⟩ ⟨1,0⟩ ⟨218,38⟩ 2) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨80,18⟩ ⟨0,0⟩ ⟨125,-144⟩ 3) (.leaf ⟨18,37⟩ ⟨1,-1⟩ ⟨208,44⟩ 5)) (.splitY3 (.leaf ⟨21,36⟩ ⟨1,-1⟩ ⟨214,48⟩ 4) (.leaf ⟨19,29⟩ ⟨1,-1⟩ ⟨218,52⟩ 4))))
private theorem c_1 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (688128) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (688128) (671744) (32768) (16384) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨21,37⟩ ⟨1,0⟩ ⟨218,30⟩ 6) (.splitY3 (.leafQ3 3) .skip)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨11,17⟩ ⟨0,0⟩ ⟨56,-4⟩ 5) (.leafQ3 4)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨18,29⟩ ⟨1,-1⟩ ⟨218,42⟩ 4) (.leaf ⟨18,26⟩ ⟨1,-1⟩ ⟨218,26⟩ 3)) (.leafQ3 3))))
private theorem c_3 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (688128) (704512) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (688128) (688128) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)))
private theorem c_5 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (753664) (688128) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (720896) (688128) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨31,56⟩ ⟨0,0⟩ ⟨152,0⟩ 3) .skip) .skip) .skip)) .skip) .skip)
private theorem c_7 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (720896) (688128) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (720896) (688128) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨27,41⟩ ⟨0,0⟩ ⟨132,-16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 7)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨19,29⟩ ⟨1,-1⟩ ⟨206,26⟩ 3) (.leaf ⟨19,27⟩ ⟨1,-1⟩ ⟨218,12⟩ 3)) (.leafQ3 3)))
private theorem c_9 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (688128) (671744) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨16,19⟩ ⟨1,-1⟩ ⟨214,-6⟩ 4) (.leaf ⟨12,16⟩ ⟨1,-1⟩ ⟨212,6⟩ 4)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leaf ⟨9,18⟩ ⟨1,-1⟩ ⟨192,52⟩ 4)) (.leafQ3 2)))
private theorem c_10 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (688128) (671744) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (671744) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leaf ⟨9,19⟩ ⟨1,-1⟩ ⟨212,70⟩ 4)) (.leafQ3 2)))
private theorem c_12 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (688128) (704512) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_13 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (688128) (704512) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (704512) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (688128) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5)))
private theorem c_16 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (753664) (688128) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (720896) (688128) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨19,32⟩ ⟨1,-1⟩ ⟨214,32⟩ 6) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨16,35⟩ ⟨0,0⟩ ⟨114,6⟩ 4) .skip) .skip))
private theorem c_18 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (688128) (671744) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨19,26⟩ ⟨1,-1⟩ ⟨214,6⟩ 2) (.leafQ3 3)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 2)))
private theorem c_19 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (688128) (671744) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (688128) (671744) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 7) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_21 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (688128) (704512) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (688128) (688128) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 .skip (.leafQ3 4)))
private theorem c_23 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (753664) (688128) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (720896) (688128) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_17 t_24
private theorem c_25 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (720896) (688128) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_17 c_24
private def t_26 : TwoVarTree := .splitY2 t_8 t_25
private theorem c_26 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (720896) (688128) (65536) (32768) t_26 = true := combine_splitY2 (by decide) c_8 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨19,28⟩ ⟨1,0⟩ ⟨218,32⟩ 2) .skip) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitX3 (.leafQ3 5) .skip))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨5,11⟩ ⟨1,-1⟩ ⟨218,58⟩ 4)) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip)) .skip)
private theorem c_27 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (720896) (753664) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_28 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (737280) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 7)) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_29 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (770048) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (753664) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_31 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (753664) (753664) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (720896) (753664) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip))
private theorem c_33 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (720896) (753664) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (720896) (753664) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (720896) (753664) (65536) (32768) t_35 = true := combine_splitY2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := .splitY3 t_26 t_35
private theorem c_36 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (720896) (720896) (65536) (65536) t_36 = true := combine_splitY3 (by decide) c_26 c_35

def s3_tree_144 : TwoVarTree := t_36
theorem s3_cert_144 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (720896) (720896) (65536) (65536) s3_tree_144 = true := c_36

end DualSmale
