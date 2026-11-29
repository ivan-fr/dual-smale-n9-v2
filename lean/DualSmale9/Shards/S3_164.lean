import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.leaf ⟨204,20⟩ ⟨1,0⟩ ⟨0,0⟩ 4))
private theorem c_0 : checkTwoVarTree true (655360) (327680) (131072) (65536) (-196608) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (589824) (458752) (65536) (65536) (-196608) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-196608) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨77,-102⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨76,-103⟩ ⟨0,0⟩ 2)) (.leaf ⟨24,29⟩ ⟨156,16⟩ ⟨0,0⟩ 3)))))
private theorem c_3 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-229376) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_4 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-163840) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-196608) (884736) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-196608) (851968) (65536) (65536) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (655360) (458752) (131072) (65536) (-196608) (851968) (65536) (65536) t_7 = true := combine_splitX2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitY2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-196608) (851968) (65536) (65536) t_8 = true := combine_splitY2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))
private theorem c_9 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-65536) (851968) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-131072) (851968) (131072) (65536) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨13,14⟩ ⟨120,-16⟩ ⟨0,0⟩ 3))))) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨48,0⟩ ⟨146,-171⟩ ⟨0,0⟩ 3)))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨14,13⟩ ⟨112,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨15,13⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,1⟩ ⟨10,0⟩ ⟨0,0⟩ 4)))) .skip)))) .skip)))
private theorem c_11 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-196608) (983040) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (655360) (327680) (131072) (65536) (-65536) (983040) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (589824) (458752) (65536) (65536) (-65536) (983040) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨56,0⟩ ⟨159,-170⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨11,9⟩ ⟨90,4⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨11,8⟩ ⟨84,0⟩ ⟨0,0⟩ 2) .skip))))))
private theorem c_14 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-98304) (950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨48,0⟩ ⟨94,-91⟩ ⟨0,-4⟩ 3) .skip) (.splitY3 (.leaf ⟨60,0⟩ ⟨161,-148⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨23,28⟩ ⟨162,16⟩ ⟨0,0⟩ 3) (.leaf ⟨32,0⟩ ⟨89,-89⟩ ⟨0,-4⟩ 2)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨24,27⟩ ⟨138,16⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨12,11⟩ ⟨66,2⟩ ⟨0,0⟩ 2) .skip))))))
private theorem c_15 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-32768) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-65536) (950272) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-65536) (1015808) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-65536) (983040) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_13 t_18
private theorem c_19 : checkTwoVarTree true (655360) (458752) (131072) (65536) (-65536) (983040) (65536) (65536) t_19 = true := combine_splitX2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitY2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-65536) (983040) (65536) (65536) t_20 = true := combine_splitY2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitX3 t_11 t_20
private theorem c_21 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-131072) (983040) (131072) (65536) t_21 = true := combine_splitX3 (by decide) c_11 c_20
private def t_22 : TwoVarTree := .splitY3 t_10 t_21
private theorem c_22 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-131072) (917504) (131072) (131072) t_22 = true := combine_splitY3 (by decide) c_10 c_21

def s3_tree_164 : TwoVarTree := t_22
theorem s3_cert_164 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-131072) (917504) (131072) (131072) s3_tree_164 = true := c_22

end DualSmale
