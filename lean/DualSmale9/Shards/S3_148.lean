import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨21,-43⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨31,-56⟩ 2)) (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨29,-57⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨64,-111⟩ 2)))))))
private theorem c_1 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (589824) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨60,-113⟩ 2) .skip) .skip)))))
private theorem c_2 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (589824) (589824) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (589824) (589824) (65536) (65536) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (589824) (589824) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨40,49⟩ ⟨0,0⟩ ⟨176,16⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_5 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (720896) (557056) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (-393216) (589824) (131072) (65536) (720896) (622592) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨39,50⟩ ⟨0,0⟩ ⟨130,-8⟩ 7) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨39,49⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 4)) (.splitX3 (.leaf ⟨40,49⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3))))
private theorem c_7 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (688128) (606208) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨20,27⟩ ⟨0,-1⟩ ⟨160,0⟩ 3) (.leafQ3 4)) (.leafQ3 3)) (.splitX3 (.leaf ⟨20,19⟩ ⟨0,-1⟩ ⟨128,-16⟩ 4) .skip)))
private theorem c_8 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (688128) (638976) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (688128) (622592) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)) .skip)
private theorem c_10 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (753664) (622592) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-458752) (720896) (65536) (65536) (720896) (622592) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (-327680) (720896) (65536) (65536) (720896) (622592) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-393216) (720896) (131072) (65536) (720896) (622592) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_6 t_13
private theorem c_14 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (720896) (622592) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_6 c_13
private def t_15 : TwoVarTree := .splitY3 t_5 t_14
private theorem c_15 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (720896) (589824) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_5 c_14
private def t_16 : TwoVarTree := .splitX3 t_4 t_15
private theorem c_16 : checkTwoVarTree true (-393216) (655360) (131072) (131072) (655360) (589824) (131072) (65536) t_16 = true := combine_splitX3 (by decide) c_4 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (-131072) (655360) (131072) (131072) (655360) (589824) (131072) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (655360) (589824) (131072) (65536) t_18 = true := combine_splitX2 (by decide) c_16 c_17

def s3_tree_148 : TwoVarTree := t_18
theorem s3_cert_148 : checkTwoVarTree true (-262144) (655360) (262144) (131072) (655360) (589824) (131072) (65536) s3_tree_148 = true := c_18

end DualSmale
