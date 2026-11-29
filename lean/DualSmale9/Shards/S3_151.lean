import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (589824) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_1 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (557056) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨35,83⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨11,-30⟩ 2)) .skip) (.splitX2 (.splitX3 (.leaf ⟨35,84⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨11,55⟩ ⟨0,0⟩ ⟨128,20⟩ 4) (.leaf ⟨13,57⟩ ⟨0,0⟩ ⟨154,24⟩ 7))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨40,-121⟩ 2) (.splitY3 (.leaf ⟨8,14⟩ ⟨0,-1⟩ ⟨102,2⟩ 3) (.leaf ⟨8,14⟩ ⟨0,-1⟩ ⟨136,4⟩ 5)))))
private theorem c_2 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (557056) (704512) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (557056) (688128) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨44,81⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨27,-58⟩ 2) (.splitY3 (.leaf ⟨11,16⟩ ⟨0,-1⟩ ⟨104,0⟩ 3) (.leaf ⟨21,14⟩ ⟨0,-1⟩ ⟨200,-56⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨92,-163⟩ 3) (.leaf ⟨9,18⟩ ⟨0,-1⟩ ⟨118,12⟩ 3)) (.splitY3 (.leaf ⟨22,21⟩ ⟨0,-1⟩ ⟨176,-32⟩ 3) .skip))))
private theorem c_4 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (622592) (671744) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨9,14⟩ ⟨0,-1⟩ ⟨132,4⟩ 6) (.splitY2 .skip (.leaf ⟨9,12⟩ ⟨0,-1⟩ ⟨162,0⟩ 5))) (.splitY3 (.leafQ3 4) (.leaf ⟨9,18⟩ ⟨0,-1⟩ ⟨204,24⟩ 8))) (.splitX3 (.splitY3 (.leaf ⟨9,18⟩ ⟨0,-1⟩ ⟨152,20⟩ 5) .skip) .skip)))
private theorem c_5 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (622592) (704512) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (622592) (688128) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-121⟩ 2) .skip) .skip))) .skip)
private theorem c_8 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (589824) (688128) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_0 t_9
private theorem c_10 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (589824) (688128) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (589824) (753664) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨10,29⟩ ⟨0,0⟩ ⟨64,-2⟩ 4) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨20,59⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨11,21⟩ ⟨1,-2⟩ ⟨216,0⟩ 3)) (.splitY3 (.leaf ⟨16,20⟩ ⟨1,-2⟩ ⟨218,-4⟩ 2) (.splitY2 .skip (.leafQ3 3)))) (.splitX3 (.splitY3 (.leaf ⟨21,60⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨11,21⟩ ⟨1,-2⟩ ⟨214,12⟩ 3)) .skip)))
private theorem c_12 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (557056) (737280) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨9,22⟩ ⟨1,-2⟩ ⟨218,14⟩ 2) (.leafQ3 5)) (.leaf ⟨9,13⟩ ⟨1,-2⟩ ⟨218,12⟩ 2)) (.splitY3 (.leafQ3 4) .skip)) .skip))
private theorem c_13 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (557056) (770048) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (557056) (753664) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leaf ⟨11,12⟩ ⟨0,-1⟩ ⟨214,-36⟩ 5)) .skip) .skip)) .skip)
private theorem c_15 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (622592) (753664) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (589824) (753664) (65536) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_11 t_18
private theorem c_19 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (589824) (753664) (65536) (32768) t_19 = true := combine_splitY2 (by decide) c_11 c_18
private def t_20 : TwoVarTree := .splitY3 t_10 t_19
private theorem c_20 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (589824) (720896) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_10 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 5) .skip) .skip)) .skip) .skip) .skip)) .skip)
private theorem c_21 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (720896) (720896) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (655360) (720896) (131072) (65536) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (655360) (720896) (131072) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (655360) (720896) (131072) (65536) t_24 = true := combine_splitX2 (by decide) c_22 c_23

def s3_tree_151 : TwoVarTree := t_24
theorem s3_cert_151 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (655360) (720896) (131072) (65536) s3_tree_151 = true := c_24

end DualSmale
