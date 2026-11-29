import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_0 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨41,68⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨37,54⟩ ⟨0,0⟩ ⟨144,20⟩ 3)) .skip)))) .skip))
private theorem c_1 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (720896) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨108,-4⟩ ⟨0,0⟩ ⟨61,-113⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨44,83⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨67,-109⟩ 2)) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨53,51⟩ ⟨0,0⟩ ⟨136,-24⟩ 4) .skip) .skip)) .skip)) .skip))
private theorem c_2 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (720896) (622592) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (720896) (589824) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (655360) (589824) (131072) (65536) t_4 = true := combine_splitX3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) .skip)
private theorem c_5 : checkTwoVarTree true (-655360) (327680) (131072) (65536) (589824) (720896) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨108,4⟩ ⟨0,0⟩ ⟨48,-121⟩ 5) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-121⟩ 2) (.leaf ⟨43,82⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) .skip))))
private theorem c_6 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (589824) (688128) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨47,121⟩ ⟨0,0⟩ ⟨136,2⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨27,60⟩ ⟨0,0⟩ ⟨78,-8⟩ 7) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,-31⟩ 3)) (.splitX3 (.leaf ⟨36,123⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip))) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨16,89⟩ ⟨0,0⟩ ⟨144,4⟩ 3) (.leaf ⟨8,41⟩ ⟨1,0⟩ ⟨218,44⟩ 4)) (.splitY3 (.leaf ⟨2,25⟩ ⟨0,0⟩ ⟨46,8⟩ 5) .skip)) .skip)))
private theorem c_7 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (557056) (753664) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨20,73⟩ ⟨0,0⟩ ⟨136,8⟩ 4) (.leaf ⟨13,45⟩ ⟨1,0⟩ ⟨218,56⟩ 3)) .skip) .skip)) .skip)
private theorem c_8 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (622592) (753664) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (589824) (753664) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY3 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-720896) (458752) (65536) (65536) (589824) (720896) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (-589824) (458752) (65536) (65536) (589824) (720896) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-655360) (458752) (131072) (65536) (589824) (720896) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_5 t_12
private theorem c_13 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (589824) (720896) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨39,83⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) .skip)) .skip) .skip) .skip)) .skip)
private theorem c_14 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (720896) (720896) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (655360) (720896) (131072) (65536) t_15 = true := combine_splitX3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY3 t_4 t_15
private theorem c_16 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (655360) (655360) (131072) (131072) t_16 = true := combine_splitY3 (by decide) c_4 c_15

def s3_tree_41 : TwoVarTree := t_16
theorem s3_cert_41 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (655360) (655360) (131072) (131072) s3_tree_41 = true := c_16

end DualSmale
