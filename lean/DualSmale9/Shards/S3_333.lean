import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,7⟩ ⟨192,-48⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)))) (.splitY3 (.leaf ⟨2,3⟩ ⟨200,-56⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨1,-1⟩ 2))))
private theorem c_0 : checkTwoVarTree true (294912) (950272) (32768) (32768) (65536) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨5,7⟩ ⟨200,-48⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨212,-24⟩ ⟨3,-2⟩ 2)))
private theorem c_1 : checkTwoVarTree true (360448) (950272) (32768) (32768) (65536) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (327680) (950272) (65536) (32768) (65536) (851968) (65536) (65536) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨4,7⟩ ⟨200,-40⟩ ⟨0,0⟩ 2) (.leaf ⟨2,7⟩ ⟨148,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨5,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 2) (.splitX3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_3 : checkTwoVarTree true (294912) (933888) (32768) (16384) (196608) (851968) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨2,3⟩ ⟨200,-40⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 3)))
private theorem c_4 : checkTwoVarTree true (294912) (966656) (32768) (16384) (196608) (851968) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (294912) (950272) (32768) (32768) (196608) (851968) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨136,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨1,-1⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)))) (.splitY3 (.leaf ⟨3,4⟩ ⟨192,-48⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2))))
private theorem c_6 : checkTwoVarTree true (360448) (950272) (32768) (32768) (196608) (851968) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (327680) (950272) (65536) (32768) (196608) (851968) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (327680) (950272) (65536) (32768) (131072) (851968) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨212,-8⟩ ⟨1,-1⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨204,-20⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨204,-40⟩ ⟨1,-1⟩ 1) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨3,-1⟩ 3)) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨204,-24⟩ ⟨1,0⟩ 3) .skip)))
private theorem c_9 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (131072) (851968) (131072) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (327680) (983040) (65536) (65536) (131072) (851968) (131072) (65536) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨2,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨2,-1⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨148,-10⟩ ⟨1,-1⟩ 2) .skip))
private theorem c_11 : checkTwoVarTree true (458752) (950272) (65536) (32768) (65536) (851968) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨3,5⟩ ⟨136,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨1,-1⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨208,-8⟩ ⟨1,-1⟩ 2))) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨212,-28⟩ ⟨3,-2⟩ 2)) .skip))
private theorem c_12 : checkTwoVarTree true (458752) (950272) (65536) (32768) (196608) (851968) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (458752) (950272) (65536) (32768) (131072) (851968) (131072) (65536) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (131072) (851968) (131072) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (458752) (983040) (65536) (65536) (131072) (851968) (131072) (65536) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX2 t_10 t_15
private theorem c_16 : checkTwoVarTree true (393216) (983040) (131072) (65536) (131072) (851968) (131072) (65536) t_16 = true := combine_splitX2 (by decide) c_10 c_15

def s3_tree_333 : TwoVarTree := t_16
theorem s3_cert_333 : checkTwoVarTree true (393216) (983040) (131072) (65536) (131072) (851968) (131072) (65536) s3_tree_333 = true := c_16

end DualSmale
