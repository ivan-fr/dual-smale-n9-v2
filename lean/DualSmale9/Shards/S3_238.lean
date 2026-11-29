import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-983040) (720896) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (131072) (851968) (131072) (65536) (-851968) (720896) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (65536) (950272) (65536) (32768) (-851968) (720896) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨1,1⟩ ⟨218,26⟩ ⟨10,-11⟩ 5) (.leaf ⟨1,1⟩ ⟨206,-90⟩ ⟨2,-8⟩ 7)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,-2⟩ ⟨7,-10⟩ 6) (.leaf ⟨1,1⟩ ⟨188,-90⟩ ⟨0,-2⟩ 5)))) .skip))
private theorem c_3 : checkTwoVarTree true (32768) (1015808) (32768) (32768) (-851968) (720896) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,1⟩ ⟨154,-8⟩ ⟨3,-5⟩ 4) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,2⟩ ⟨128,0⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨1,1⟩ ⟨218,-10⟩ ⟨5,-7⟩ 3)) (.splitY2 (.leaf ⟨1,1⟩ ⟨218,42⟩ ⟨7,-7⟩ 4) (.leaf ⟨1,1⟩ ⟨218,-34⟩ ⟨3,-6⟩ 3)))) .skip))
private theorem c_4 : checkTwoVarTree true (98304) (1015808) (32768) (32768) (-851968) (720896) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (65536) (1015808) (65536) (32768) (-851968) (720896) (65536) (65536) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_2 t_5
private theorem c_6 : checkTwoVarTree true (65536) (983040) (65536) (65536) (-851968) (720896) (65536) (65536) t_6 = true := combine_splitY2 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (196608) (950272) (65536) (32768) (-851968) (720896) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,4⟩ ⟨160,-16⟩ ⟨1,-1⟩ 5) .skip)) (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨130,30⟩ ⟨2,-3⟩ 5)) .skip)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,1⟩ ⟨154,52⟩ ⟨4,-7⟩ 6)) (.leaf ⟨0,1⟩ ⟨218,84⟩ ⟨3,-2⟩ 4)) (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨182,72⟩ ⟨3,-4⟩ 4) (.leaf ⟨0,1⟩ ⟨106,0⟩ ⟨1,-1⟩ 5)) (.leaf ⟨0,1⟩ ⟨218,56⟩ ⟨1,-2⟩ 3)))) .skip))
private theorem c_8 : checkTwoVarTree true (163840) (1015808) (32768) (32768) (-851968) (720896) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,1⟩ ⟨118,72⟩ ⟨3,-3⟩ 5)) .skip) (.splitY3 (.leaf ⟨0,9⟩ ⟨128,0⟩ ⟨0,0⟩ 8) .skip)) (.splitY2 (.leaf ⟨2,1⟩ ⟨218,-90⟩ ⟨0,-4⟩ 3) (.leaf ⟨1,2⟩ ⟨218,-84⟩ ⟨1,-2⟩ 4)))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨0,1⟩ ⟨154,16⟩ ⟨1,-2⟩ 6) (.leaf ⟨0,3⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip))
private theorem c_9 : checkTwoVarTree true (229376) (1015808) (32768) (32768) (-851968) (720896) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (-851968) (720896) (65536) (65536) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (196608) (983040) (65536) (65536) (-851968) (720896) (65536) (65536) t_11 = true := combine_splitY2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitX2 t_6 t_11
private theorem c_12 : checkTwoVarTree true (131072) (983040) (131072) (65536) (-851968) (720896) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitY2 t_1 t_12
private theorem c_13 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-851968) (720896) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .splitX3 t_0 t_13
private theorem c_14 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-917504) (720896) (131072) (65536) t_14 = true := combine_splitX3 (by decide) c_0 c_13

def s3_tree_238 : TwoVarTree := t_14
theorem s3_cert_238 : checkTwoVarTree true (131072) (917504) (131072) (131072) (-917504) (720896) (131072) (65536) s3_tree_238 = true := c_14

end DualSmale
