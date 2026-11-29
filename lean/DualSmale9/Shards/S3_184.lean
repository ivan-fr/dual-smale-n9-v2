import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨144,14⟩ ⟨0,0⟩ ⟨0,1⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨120,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitY3 (.leaf ⟨130,-6⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 8))))))
private theorem c_0 : checkTwoVarTree true (65536) (851968) (65536) (65536) (-983040) (65536) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-1015808) (32768) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-950272) (32768) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.leaf ⟨144,-36⟩ ⟨0,0⟩ ⟨0,1⟩ 3))
private theorem c_3 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-950272) (32768) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.leaf ⟨134,26⟩ ⟨0,0⟩ ⟨-1,0⟩ 5) (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.leaf ⟨142,-32⟩ ⟨0,0⟩ ⟨0,1⟩ 2)) (.splitY2 (.splitY3 (.leaf ⟨130,26⟩ ⟨-3,-5⟩ ⟨-1,0⟩ 4) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨0,1⟩ 2) (.leaf ⟨0,0⟩ ⟨138,0⟩ ⟨1,0⟩ 7))))))
private theorem c_4 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-950272) (32768) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-950272) (32768) (32768) (32768) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-950272) (32768) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-983040) (32768) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-1015808) (98304) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (196608) (819200) (65536) (32768) (-950272) (98304) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.leaf ⟨128,16⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 2)))
private theorem c_10 : checkTwoVarTree true (163840) (884736) (32768) (32768) (-950272) (98304) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨136,-36⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨128,34⟩ ⟨-1,-14⟩ ⟨-1,0⟩ 3)))
private theorem c_11 : checkTwoVarTree true (229376) (868352) (32768) (16384) (-950272) (98304) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨132,-28⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨-3,-14⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,0⟩ 1)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨37,-121⟩ ⟨0,0⟩ 3))))
private theorem c_12 : checkTwoVarTree true (212992) (901120) (16384) (16384) (-950272) (98304) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨134,-24⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.splitX3 .skip (.leaf ⟨17,127⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨124,-30⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨0,1⟩ ⟨144,0⟩ ⟨1,0⟩ 5)) (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨148,0⟩ ⟨1,0⟩ 6))))
private theorem c_13 : checkTwoVarTree true (245760) (901120) (16384) (16384) (-950272) (98304) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (229376) (901120) (32768) (16384) (-950272) (98304) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (229376) (884736) (32768) (32768) (-950272) (98304) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX2 t_10 t_15
private theorem c_16 : checkTwoVarTree true (196608) (884736) (65536) (32768) (-950272) (98304) (32768) (32768) t_16 = true := combine_splitX2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitY2 t_9 t_16
private theorem c_17 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-950272) (98304) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitX3 t_8 t_17
private theorem c_18 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-983040) (98304) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_8 c_17
private def t_19 : TwoVarTree := .splitY3 t_7 t_18
private theorem c_19 : checkTwoVarTree true (196608) (851968) (65536) (65536) (-983040) (65536) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_7 c_18
private def t_20 : TwoVarTree := .splitX2 t_0 t_19
private theorem c_20 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-983040) (65536) (65536) (65536) t_20 = true := combine_splitX2 (by decide) c_0 c_19

def s3_tree_184 : TwoVarTree := t_20
theorem s3_cert_184 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-983040) (65536) (65536) (65536) s3_tree_184 = true := c_20

end DualSmale
