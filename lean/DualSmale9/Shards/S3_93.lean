import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨76,28⟩ ⟨-1,-5⟩ ⟨0,0⟩ 4))))
private theorem c_0 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (-589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))))
private theorem c_1 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (-589824) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (-589824) (589824) (65536) (65536) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨208,72⟩ ⟨1,0⟩ 4) (.leaf ⟨0,1⟩ ⟨32,0⟩ ⟨0,0⟩ 2)))))
private theorem c_3 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (-589824) (589824) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-3,-12⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨64,0⟩ ⟨-1,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,4⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_4 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (-589824) (589824) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (-589824) (589824) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨148,-42⟩ ⟨-1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨212,78⟩ ⟨2,-5⟩ 6)) (.leaf ⟨104,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,2⟩ ⟨206,-78⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_6 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (-589824) (589824) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨-4,-15⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨196,-16⟩ ⟨-1,-5⟩ 4) (.leaf ⟨0,2⟩ ⟨208,-54⟩ ⟨-1,-2⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨160,-42⟩ ⟨-1,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨212,-60⟩ ⟨-1,-3⟩ 3))) (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 1)))
private theorem c_7 : checkTwoVarTree true (-32768) (933888) (32768) (16384) (-589824) (589824) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨-2,-7⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨0,2⟩ ⟨218,-74⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,2⟩ ⟨214,-78⟩ ⟨-1,-1⟩ 3)) (.leaf ⟨0,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3)))
private theorem c_8 : checkTwoVarTree true (-32768) (966656) (32768) (16384) (-589824) (589824) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (-589824) (589824) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (-589824) (589824) (65536) (65536) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 1))))
private theorem c_11 : checkTwoVarTree true (-98304) (1015808) (32768) (32768) (-589824) (589824) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,1⟩ ⟨16,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨-1,6⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))))
private theorem c_12 : checkTwoVarTree true (-32768) (1015808) (32768) (32768) (-589824) (589824) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (-589824) (589824) (65536) (65536) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (-589824) (589824) (65536) (65536) t_14 = true := combine_splitY2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .splitX2 t_5 t_14
private theorem c_15 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (-589824) (589824) (65536) (65536) t_15 = true := combine_splitX2 (by decide) c_5 c_14
private def t_16 : TwoVarTree := .splitY2 t_2 t_15
private theorem c_16 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-589824) (589824) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_2 c_15

def s3_tree_93 : TwoVarTree := t_16
theorem s3_cert_93 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (-589824) (589824) (65536) (65536) s3_tree_93 = true := c_16

end DualSmale
