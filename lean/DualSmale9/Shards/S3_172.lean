import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))))
private theorem c_0 : checkTwoVarTree true (655360) (393216) (131072) (131072) (65536) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))
private theorem c_1 : checkTwoVarTree true (655360) (327680) (131072) (65536) (196608) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (589824) (458752) (65536) (65536) (196608) (851968) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_3 : checkTwoVarTree true (720896) (458752) (65536) (65536) (196608) (819200) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 3) (.leaf ⟨21,18⟩ ⟨52,0⟩ ⟨0,0⟩ 2)))))
private theorem c_4 : checkTwoVarTree true (720896) (458752) (65536) (65536) (163840) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))
private theorem c_5 : checkTwoVarTree true (720896) (425984) (65536) (32768) (229376) (884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-15⟩ 2) .skip)
private theorem c_6 : checkTwoVarTree true (688128) (491520) (32768) (32768) (229376) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨1,-15⟩ 4) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨97,-84⟩ ⟨0,0⟩ 2) (.leaf ⟨71,44⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_7 : checkTwoVarTree true (753664) (475136) (32768) (16384) (229376) (884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨76,0⟩ ⟨0,0⟩ ⟨1,-15⟩ 5) (.splitX3 (.leaf ⟨68,0⟩ ⟨90,-91⟩ ⟨1,-15⟩ 3) .skip)) (.splitY3 (.leaf ⟨68,63⟩ ⟨80,0⟩ ⟨13,-11⟩ 2) (.splitX3 (.leaf ⟨41,36⟩ ⟨134,0⟩ ⟨0,0⟩ 2) (.leaf ⟨41,36⟩ ⟨120,0⟩ ⟨11,-11⟩ 4)))) (.leaf ⟨21,18⟩ ⟨56,0⟩ ⟨0,0⟩ 3))
private theorem c_8 : checkTwoVarTree true (753664) (507904) (32768) (16384) (229376) (884736) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (753664) (491520) (32768) (32768) (229376) (884736) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (720896) (491520) (65536) (32768) (229376) (884736) (32768) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitY2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (720896) (458752) (65536) (65536) (229376) (884736) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitX3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (720896) (458752) (65536) (65536) (196608) (884736) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := .splitY3 t_3 t_12
private theorem c_13 : checkTwoVarTree true (720896) (458752) (65536) (65536) (196608) (851968) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_3 c_12
private def t_14 : TwoVarTree := .splitX2 t_2 t_13
private theorem c_14 : checkTwoVarTree true (655360) (458752) (131072) (65536) (196608) (851968) (65536) (65536) t_14 = true := combine_splitX2 (by decide) c_2 c_13
private def t_15 : TwoVarTree := .splitY2 t_1 t_14
private theorem c_15 : checkTwoVarTree true (655360) (393216) (131072) (131072) (196608) (851968) (65536) (65536) t_15 = true := combine_splitY2 (by decide) c_1 c_14
private def t_16 : TwoVarTree := .splitX3 t_0 t_15
private theorem c_16 : checkTwoVarTree true (655360) (393216) (131072) (131072) (131072) (851968) (131072) (65536) t_16 = true := combine_splitX3 (by decide) c_0 c_15
private def t_17 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨91,-90⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨23,28⟩ ⟨144,16⟩ ⟨0,0⟩ 2) (.leaf ⟨23,32⟩ ⟨152,32⟩ ⟨0,0⟩ 3)) .skip)) (.splitY2 (.splitY3 (.leaf ⟨24,23⟩ ⟨116,8⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨12,9⟩ ⟨54,-4⟩ ⟨0,0⟩ 2) .skip)))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨24,15⟩ ⟨86,-16⟩ ⟨0,0⟩ 4))) .skip) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨84,-4⟩ ⟨172,-175⟩ ⟨-1,-15⟩ 6) .skip) (.splitY3 (.leaf ⟨12,7⟩ ⟨48,-8⟩ ⟨0,0⟩ 2) .skip))))))) .skip)))
private theorem c_17 : checkTwoVarTree true (655360) (393216) (131072) (131072) (65536) (983040) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX3 (.leaf ⟨72,0⟩ ⟨150,-131⟩ ⟨0,-15⟩ 4) .skip))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨72,0⟩ ⟨165,-136⟩ ⟨0,-17⟩ 3) (.splitX2 .skip (.leaf ⟨24,21⟩ ⟨106,4⟩ ⟨0,0⟩ 2))) (.splitX3 (.leaf ⟨6,5⟩ ⟨27,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,11⟩ ⟨54,0⟩ ⟨0,0⟩ 2))))) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.leaf ⟨6,5⟩ ⟨27,0⟩ ⟨0,0⟩ 2)) .skip)))) .skip)))) .skip)))
private theorem c_18 : checkTwoVarTree true (655360) (393216) (131072) (131072) (196608) (983040) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (655360) (393216) (131072) (131072) (131072) (983040) (131072) (65536) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_16 t_19
private theorem c_20 : checkTwoVarTree true (655360) (393216) (131072) (131072) (131072) (917504) (131072) (131072) t_20 = true := combine_splitY3 (by decide) c_16 c_19

def s3_tree_172 : TwoVarTree := t_20
theorem s3_cert_172 : checkTwoVarTree true (655360) (393216) (131072) (131072) (131072) (917504) (131072) (131072) s3_tree_172 = true := c_20

end DualSmale
