import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (655360) (720896) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (589824) (131072) (65536) (589824) (688128) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨68,0⟩ ⟨0,0⟩ ⟨91,-130⟩ 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨52,-16⟩ ⟨0,0⟩ ⟨36,-133⟩ 2) (.leaf ⟨30,39⟩ ⟨0,0⟩ ⟨152,-16⟩ 2)) .skip)))) .skip)
private theorem c_2 : checkTwoVarTree true (327680) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨36,0⟩ ⟨0,0⟩ ⟨39,-56⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨53,104⟩ ⟨78,0⟩ ⟨0,0⟩ 1) (.leaf ⟨120,0⟩ ⟨56,-117⟩ ⟨8,-13⟩ 4)) (.leaf ⟨128,0⟩ ⟨49,-118⟩ ⟨0,0⟩ 7))))
private theorem c_3 : checkTwoVarTree true (458752) (720896) (65536) (65536) (557056) (671744) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨30,65⟩ ⟨0,0⟩ ⟨128,16⟩ 2) (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨100,-147⟩ 3)))
private theorem c_4 : checkTwoVarTree true (458752) (688128) (65536) (32768) (557056) (704512) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨15,23⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨30,47⟩ ⟨0,0⟩ ⟨152,0⟩ 2)) (.splitY3 (.leaf ⟨16,19⟩ ⟨0,0⟩ ⟨62,-4⟩ 2) (.leaf ⟨32,39⟩ ⟨0,0⟩ ⟨144,-12⟩ 2)))
private theorem c_5 : checkTwoVarTree true (425984) (753664) (32768) (32768) (557056) (704512) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨45,84⟩ ⟨128,0⟩ ⟨3,0⟩ 2) (.leaf ⟨27,58⟩ ⟨136,8⟩ ⟨0,0⟩ 1)) (.leaf ⟨30,55⟩ ⟨24,0⟩ ⟨128,14⟩ 2)) (.splitY3 (.leaf ⟨16,23⟩ ⟨0,0⟩ ⟨60,0⟩ 2) (.leaf ⟨32,39⟩ ⟨0,0⟩ ⟨130,-8⟩ 2)))
private theorem c_6 : checkTwoVarTree true (491520) (753664) (32768) (32768) (557056) (704512) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (458752) (753664) (65536) (32768) (557056) (704512) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (458752) (720896) (65536) (65536) (557056) (704512) (32768) (16384) t_8 = true := combine_splitY2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY3 t_3 t_8
private theorem c_9 : checkTwoVarTree true (458752) (720896) (65536) (65536) (557056) (688128) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨28,35⟩ ⟨0,0⟩ ⟨68,0⟩ 2) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨40,49⟩ ⟨0,0⟩ ⟨128,0⟩ 1) (.leaf ⟨33,37⟩ ⟨0,0⟩ ⟨114,-8⟩ 2)) (.splitY3 (.leaf ⟨35,48⟩ ⟨0,0⟩ ⟨128,8⟩ 2) .skip)) (.splitX3 (.splitY3 (.leaf ⟨56,73⟩ ⟨31,-5⟩ ⟨128,2⟩ 2) (.leaf ⟨33,45⟩ ⟨0,0⟩ ⟨112,0⟩ 2)) (.splitY3 (.leaf ⟨35,48⟩ ⟨0,0⟩ ⟨112,6⟩ 2) (.leaf ⟨35,37⟩ ⟨0,0⟩ ⟨112,-8⟩ 2)))))
private theorem c_10 : checkTwoVarTree true (458752) (720896) (65536) (65536) (622592) (671744) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨11,14⟩ ⟨0,0⟩ ⟨48,0⟩ 2) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨33,46⟩ ⟨0,0⟩ ⟨136,8⟩ 2) (.splitY2 .skip (.leaf ⟨33,39⟩ ⟨15,-3⟩ ⟨132,-4⟩ 2))) (.splitY3 (.leaf ⟨35,42⟩ ⟨0,0⟩ ⟨136,-4⟩ 3) (.splitY2 .skip (.leafQ3 4))))))
private theorem c_11 : checkTwoVarTree true (458752) (720896) (65536) (65536) (622592) (704512) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (458752) (720896) (65536) (65536) (622592) (688128) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (458752) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX2 t_2 t_13
private theorem c_14 : checkTwoVarTree true (393216) (720896) (131072) (65536) (589824) (688128) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_2 c_13
private def t_15 : TwoVarTree := .splitY2 t_1 t_14
private theorem c_15 : checkTwoVarTree true (393216) (655360) (131072) (131072) (589824) (688128) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_1 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (393216) (589824) (131072) (65536) (589824) (753664) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .skip
private theorem c_17 : checkTwoVarTree true (327680) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨97,-147⟩ 2) .skip) .skip))
private theorem c_18 : checkTwoVarTree true (458752) (688128) (65536) (32768) (557056) (737280) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨15,20⟩ ⟨0,0⟩ ⟨80,-4⟩ 2) (.leaf ⟨17,23⟩ ⟨0,0⟩ ⟨102,-8⟩ 3)) .skip)
private theorem c_19 : checkTwoVarTree true (425984) (753664) (32768) (32768) (557056) (737280) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨15,20⟩ ⟨0,0⟩ ⟨64,-4⟩ 2) (.leaf ⟨15,20⟩ ⟨10,-1⟩ ⟨64,-2⟩ 2)) (.splitY2 (.leaf ⟨30,41⟩ ⟨12,-1⟩ ⟨144,-4⟩ 2) (.leaf ⟨17,39⟩ ⟨8,0⟩ ⟨132,20⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨32,36⟩ ⟨7,-2⟩ ⟨126,-16⟩ 2) (.leaf ⟨9,11⟩ ⟨0,0⟩ ⟨44,-2⟩ 2)) (.splitY2 .skip (.leaf ⟨18,23⟩ ⟨0,0⟩ ⟨104,0⟩ 2))))
private theorem c_20 : checkTwoVarTree true (491520) (753664) (32768) (32768) (557056) (737280) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (458752) (753664) (65536) (32768) (557056) (737280) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitY2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (458752) (720896) (65536) (65536) (557056) (737280) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨17,23⟩ ⟨0,0⟩ ⟨112,0⟩ 3)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip))))
private theorem c_23 : checkTwoVarTree true (458752) (720896) (65536) (65536) (557056) (770048) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (458752) (720896) (65536) (65536) (557056) (753664) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨19,38⟩ ⟨0,0⟩ ⟨136,32⟩ 2)) (.splitY2 .skip (.leafQ3 3))) .skip))) .skip)
private theorem c_25 : checkTwoVarTree true (458752) (720896) (65536) (65536) (622592) (753664) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (458752) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (393216) (720896) (131072) (65536) (589824) (753664) (65536) (32768) t_27 = true := combine_splitX2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitY2 t_16 t_27
private theorem c_28 : checkTwoVarTree true (393216) (655360) (131072) (131072) (589824) (753664) (65536) (32768) t_28 = true := combine_splitY2 (by decide) c_16 c_27
private def t_29 : TwoVarTree := .splitY3 t_15 t_28
private theorem c_29 : checkTwoVarTree true (393216) (655360) (131072) (131072) (589824) (720896) (65536) (65536) t_29 = true := combine_splitY3 (by decide) c_15 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨37,50⟩ ⟨0,0⟩ ⟨128,16⟩ 2) (.leaf ⟨37,41⟩ ⟨0,0⟩ ⟨128,-2⟩ 3)) .skip))) .skip) .skip))) .skip)
private theorem c_30 : checkTwoVarTree true (393216) (655360) (131072) (131072) (720896) (720896) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (393216) (655360) (131072) (131072) (655360) (720896) (131072) (65536) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX2 t_0 t_31
private theorem c_32 : checkTwoVarTree true (262144) (655360) (262144) (131072) (655360) (720896) (131072) (65536) t_32 = true := combine_splitX2 (by decide) c_0 c_31

def s3_tree_376 : TwoVarTree := t_32
theorem s3_cert_376 : checkTwoVarTree true (262144) (655360) (262144) (131072) (655360) (720896) (131072) (65536) s3_tree_376 = true := c_32

end DualSmale
