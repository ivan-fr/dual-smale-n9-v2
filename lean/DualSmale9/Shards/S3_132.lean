import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_0 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (65536) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (65536) (884736) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leafQ3 5) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_2 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (32768) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_3 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (98304) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (65536) (884736) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_5 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (65536) (884736) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (65536) (884736) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (65536) (884736) (65536) (32768) t_7 = true := combine_splitY2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitY3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (65536) (851968) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))))
private theorem c_9 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (196608) (819200) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (196608) (884736) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leaf ⟨3,69⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3))) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_11 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (163840) (868352) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_12 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (163840) (901120) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (163840) (884736) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨-1,67⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leafQ3 3)) (.splitY3 (.leaf ⟨4,47⟩ ⟨0,0⟩ ⟨134,-12⟩ 3) .skip)) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.leafQ3 5))))
private theorem c_14 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (229376) (868352) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) .skip)))
private theorem c_15 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (229376) (901120) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (229376) (884736) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (196608) (884736) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip)) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) .skip) .skip)) .skip))
private theorem c_18 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (196608) (884736) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (196608) (884736) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_10 t_19
private theorem c_20 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (196608) (884736) (65536) (32768) t_20 = true := combine_splitY2 (by decide) c_10 c_19
private def t_21 : TwoVarTree := .splitY3 t_9 t_20
private theorem c_21 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (196608) (851968) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_9 c_20
private def t_22 : TwoVarTree := .splitX3 t_8 t_21
private theorem c_22 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (131072) (851968) (131072) (65536) t_22 = true := combine_splitX3 (by decide) c_8 c_21
private def t_23 : TwoVarTree := .skip
private theorem c_23 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (131072) (851968) (131072) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (131072) (851968) (131072) (65536) t_24 = true := combine_splitX2 (by decide) c_22 c_23

def s3_tree_132 : TwoVarTree := t_24
theorem s3_cert_132 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (131072) (851968) (131072) (65536) s3_tree_132 = true := c_24

end DualSmale
