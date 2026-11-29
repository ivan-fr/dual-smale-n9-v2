import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (131072) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))))) .skip)
private theorem c_1 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (393216) (655360) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (393216) (589824) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_3 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (327680) (720896) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,-55⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))))
private theorem c_4 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (458752) (720896) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_5 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (458752) (688128) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 4)))))
private theorem c_6 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (458752) (753664) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,-123⟩ 3) (.leaf ⟨36,123⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨-6,0⟩ ⟨158,-84⟩ ⟨0,7⟩ 2) (.splitX3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨20,91⟩ ⟨0,0⟩ ⟨128,4⟩ 5)))) .skip)))))
private theorem c_7 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (458752) (753664) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (458752) (753664) (65536) (32768) t_8 = true := combine_splitY2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_9 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (425984) (753664) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_10 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (737280) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨33,123⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨19,61⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.splitX3 (.leaf ⟨18,61⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨64,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨32,107⟩ ⟨0,0⟩ ⟨128,-4⟩ 7) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-64⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-123⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨12,-127⟩ 3))))
private theorem c_11 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (770048) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (491520) (753664) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (458752) (753664) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (458752) (753664) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitY3 t_5 t_14
private theorem c_15 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (458752) (720896) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_5 c_14
private def t_16 : TwoVarTree := .splitY2 t_4 t_15
private theorem c_16 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (458752) (720896) (65536) (65536) t_16 = true := combine_splitY2 (by decide) c_4 c_15
private def t_17 : TwoVarTree := .splitX3 t_3 t_16
private theorem c_17 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (393216) (720896) (131072) (65536) t_17 = true := combine_splitX3 (by decide) c_3 c_16
private def t_18 : TwoVarTree := .splitY3 t_2 t_17
private theorem c_18 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (393216) (655360) (131072) (131072) t_18 = true := combine_splitY3 (by decide) c_2 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (393216) (589824) (131072) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_20 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (327680) (720896) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) .skip)
private theorem c_21 : checkTwoVarTree true (-655360) (327680) (131072) (65536) (458752) (720896) (65536) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨35,122⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨42,121⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,-122⟩ 3) .skip))))) .skip))
private theorem c_22 : checkTwoVarTree true (-655360) (458752) (131072) (65536) (458752) (720896) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (458752) (720896) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX3 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (393216) (720896) (131072) (65536) t_24 = true := combine_splitX3 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitY3 t_19 t_24
private theorem c_25 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (393216) (655360) (131072) (131072) t_25 = true := combine_splitY3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitX2 t_18 t_25
private theorem c_26 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (393216) (655360) (131072) (131072) t_26 = true := combine_splitX2 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .splitY2 t_1 t_26
private theorem c_27 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (393216) (655360) (131072) (131072) t_27 = true := combine_splitY2 (by decide) c_1 c_26
private def t_28 : TwoVarTree := .splitX3 t_0 t_27
private theorem c_28 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (262144) (655360) (262144) (131072) t_28 = true := combine_splitX3 (by decide) c_0 c_27

def s3_tree_20 : TwoVarTree := t_28
theorem s3_cert_20 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (262144) (655360) (262144) (131072) s3_tree_20 = true := c_28

end DualSmale
