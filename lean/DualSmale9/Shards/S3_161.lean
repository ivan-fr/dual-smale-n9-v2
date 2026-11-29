import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_0 : checkTwoVarTree true (655360) (327680) (131072) (65536) (-458752) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (589824) (458752) (65536) (65536) (-458752) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_2 : checkTwoVarTree true (720896) (425984) (65536) (32768) (-458752) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_3 : checkTwoVarTree true (688128) (491520) (32768) (32768) (-458752) (819200) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨104,0⟩ ⟨95,-86⟩ ⟨0,0⟩ 1) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨94,-87⟩ ⟨0,0⟩ 1) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_4 : checkTwoVarTree true (753664) (475136) (32768) (16384) (-458752) (819200) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨88,-93⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨40,0⟩ ⟨93,-128⟩ ⟨0,0⟩ 8) .skip) (.splitY3 (.leaf ⟨29,27⟩ ⟨178,-32⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨14,13⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨90,-91⟩ ⟨0,0⟩ 2) (.leaf ⟨41,42⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨128,0⟩ ⟨93,-87⟩ ⟨0,0⟩ 2)))
private theorem c_5 : checkTwoVarTree true (753664) (507904) (32768) (16384) (-458752) (819200) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (753664) (491520) (32768) (32768) (-458752) (819200) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (720896) (491520) (65536) (32768) (-458752) (819200) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-458752) (819200) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨12,12⟩ ⟨144,-2⟩ ⟨0,-1⟩ 3))))) .skip))))
private theorem c_9 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-458752) (884736) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-458752) (851968) (65536) (65536) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_1 t_10
private theorem c_11 : checkTwoVarTree true (655360) (458752) (131072) (65536) (-458752) (851968) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := .splitY2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-458752) (851968) (65536) (65536) t_12 = true := combine_splitY2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_13 : checkTwoVarTree true (655360) (327680) (131072) (65536) (-327680) (851968) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (589824) (458752) (65536) (65536) (-327680) (851968) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))))
private theorem c_15 : checkTwoVarTree true (720896) (425984) (65536) (32768) (-327680) (851968) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨64,0⟩ ⟨43,-47⟩ ⟨0,0⟩ 2) .skip))))))
private theorem c_16 : checkTwoVarTree true (688128) (491520) (32768) (32768) (-327680) (851968) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨28,41⟩ ⟨144,16⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨40,12⟩ ⟨156,-113⟩ ⟨0,0⟩ 6) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨83,-97⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨24,15⟩ ⟨84,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨82,-99⟩ ⟨0,0⟩ 4))))))
private theorem c_17 : checkTwoVarTree true (753664) (475136) (32768) (16384) (-327680) (851968) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_18 : checkTwoVarTree true (753664) (507904) (32768) (16384) (-327680) (819200) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨71,-107⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨42,-2⟩ ⟨143,-185⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨16,13⟩ ⟨120,-18⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨25,30⟩ ⟨212,-4⟩ ⟨1,-2⟩ 3)))))
private theorem c_19 : checkTwoVarTree true (753664) (507904) (32768) (16384) (-360448) (884736) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨92,-89⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨27,28⟩ ⟨164,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨46,0⟩ ⟨115,-109⟩ ⟨0,0⟩ 2) (.leaf ⟨11,1⟩ ⟨39,-45⟩ ⟨0,0⟩ 7)) (.splitY3 (.leaf ⟨32,0⟩ ⟨83,-79⟩ ⟨0,0⟩ 2) (.leaf ⟨13,13⟩ ⟨104,-16⟩ ⟨0,0⟩ 3))))
private theorem c_20 : checkTwoVarTree true (753664) (507904) (32768) (16384) (-294912) (884736) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (753664) (507904) (32768) (16384) (-327680) (884736) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY3 t_18 t_21
private theorem c_22 : checkTwoVarTree true (753664) (507904) (32768) (16384) (-327680) (851968) (65536) (65536) t_22 = true := combine_splitY3 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitY2 t_17 t_22
private theorem c_23 : checkTwoVarTree true (753664) (491520) (32768) (32768) (-327680) (851968) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := .splitX2 t_16 t_23
private theorem c_24 : checkTwoVarTree true (720896) (491520) (65536) (32768) (-327680) (851968) (65536) (65536) t_24 = true := combine_splitX2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := .splitY2 t_15 t_24
private theorem c_25 : checkTwoVarTree true (720896) (458752) (65536) (65536) (-327680) (851968) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_15 c_24
private def t_26 : TwoVarTree := .splitX2 t_14 t_25
private theorem c_26 : checkTwoVarTree true (655360) (458752) (131072) (65536) (-327680) (851968) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_14 c_25
private def t_27 : TwoVarTree := .splitY2 t_13 t_26
private theorem c_27 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-327680) (851968) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_13 c_26
private def t_28 : TwoVarTree := .splitX3 t_12 t_27
private theorem c_28 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-393216) (851968) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_12 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-393216) (983040) (131072) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-393216) (917504) (131072) (131072) t_30 = true := combine_splitY3 (by decide) c_28 c_29

def s3_tree_161 : TwoVarTree := t_30
theorem s3_cert_161 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-393216) (917504) (131072) (131072) s3_tree_161 = true := c_30

end DualSmale
