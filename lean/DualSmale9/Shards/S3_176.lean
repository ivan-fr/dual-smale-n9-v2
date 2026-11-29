import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_0 : checkTwoVarTree true (655360) (327680) (131072) (65536) (327680) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (589824) (458752) (65536) (65536) (327680) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨97,89⟩ ⟨128,0⟩ ⟨14,-9⟩ 2) (.leaf ⟨144,6⟩ ⟨113,-83⟩ ⟨0,0⟩ 1))))))
private theorem c_2 : checkTwoVarTree true (720896) (458752) (65536) (65536) (327680) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨2,-15⟩ 2) .skip))
private theorem c_3 : checkTwoVarTree true (720896) (425984) (65536) (32768) (294912) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨3,-30⟩ 2) .skip) .skip)
private theorem c_4 : checkTwoVarTree true (688128) (491520) (32768) (32768) (294912) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨93,-87⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨72,0⟩ ⟨49,-41⟩ ⟨3,-15⟩ 3) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨97,-83⟩ ⟨6,-31⟩ 5) (.splitX3 (.leaf ⟨14,11⟩ ⟨38,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_5 : checkTwoVarTree true (753664) (475136) (32768) (16384) (294912) (884736) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-30⟩ 5) .skip) (.splitY3 (.leaf ⟨68,63⟩ ⟨144,0⟩ ⟨16,-10⟩ 2) .skip)) (.splitY2 (.splitY3 (.leaf ⟨132,0⟩ ⟨120,-100⟩ ⟨6,-31⟩ 3) (.splitX3 (.leaf ⟨112,0⟩ ⟨160,-132⟩ ⟨5,-32⟩ 3) (.splitX2 .skip (.leaf ⟨96,-16⟩ ⟨117,-134⟩ ⟨4,-32⟩ 3)))) (.splitY3 (.leaf ⟨71,55⟩ ⟨128,0⟩ ⟨12,-10⟩ 2) (.splitX3 (.leaf ⟨96,-8⟩ ⟨133,-131⟩ ⟨3,-32⟩ 4) (.leaf ⟨21,16⟩ ⟨52,-2⟩ ⟨7,-6⟩ 5)))))
private theorem c_6 : checkTwoVarTree true (753664) (507904) (32768) (16384) (294912) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (753664) (491520) (32768) (32768) (294912) (884736) (32768) (32768) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (720896) (491520) (65536) (32768) (294912) (884736) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (720896) (458752) (65536) (65536) (294912) (884736) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨110,0⟩ ⟨84,-69⟩ ⟨9,-33⟩ 4) (.splitY2 .skip (.leaf ⟨64,-8⟩ ⟨49,-49⟩ ⟨4,-25⟩ 5)))) (.splitX2 (.splitX3 (.splitY2 .skip (.leaf ⟨68,47⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX3 (.leaf ⟨112,4⟩ ⟨111,-83⟩ ⟨12,-35⟩ 3) (.leaf ⟨128,-16⟩ ⟨114,-119⟩ ⟨9,-47⟩ 3)))) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨43,36⟩ ⟨120,2⟩ ⟨16,-10⟩ 2))))) .skip))))
private theorem c_10 : checkTwoVarTree true (720896) (458752) (65536) (65536) (360448) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (720896) (458752) (65536) (65536) (327680) (884736) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_2 t_11
private theorem c_12 : checkTwoVarTree true (720896) (458752) (65536) (65536) (327680) (851968) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_2 c_11
private def t_13 : TwoVarTree := .splitX2 t_1 t_12
private theorem c_13 : checkTwoVarTree true (655360) (458752) (131072) (65536) (327680) (851968) (65536) (65536) t_13 = true := combine_splitX2 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .splitY2 t_0 t_13
private theorem c_14 : checkTwoVarTree true (655360) (393216) (131072) (131072) (327680) (851968) (65536) (65536) t_14 = true := combine_splitY2 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)) .skip) .skip))
private theorem c_15 : checkTwoVarTree true (655360) (327680) (131072) (65536) (458752) (851968) (65536) (65536) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (589824) (458752) (65536) (65536) (458752) (851968) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨94,0⟩ ⟨0,0⟩ ⟨10,-29⟩ 4) .skip))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 .skip (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨130,0⟩ ⟨0,0⟩ ⟨18,-51⟩ 6)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-49⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨81,-73⟩ ⟨17,-50⟩ 2) .skip) (.leaf ⟨71,64⟩ ⟨128,12⟩ ⟨0,0⟩ 2))))))
private theorem c_17 : checkTwoVarTree true (720896) (458752) (65536) (65536) (425984) (819200) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8)) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨23,-50⟩ 2) (.splitY2 (.leaf ⟨104,-8⟩ ⟨0,0⟩ ⟨22,-65⟩ 4) (.leaf ⟨128,-16⟩ ⟨11,-10⟩ ⟨35,-98⟩ 6))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨30,-79⟩ 4)))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨102,-16⟩ ⟨20,-21⟩ ⟨26,-79⟩ 6) .skip)) .skip)))))
private theorem c_18 : checkTwoVarTree true (720896) (458752) (65536) (65536) (491520) (819200) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (720896) (458752) (65536) (65536) (458752) (819200) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨43,36⟩ ⟨102,0⟩ ⟨0,0⟩ 1))) .skip))) .skip))) .skip)
private theorem c_20 : checkTwoVarTree true (720896) (458752) (65536) (65536) (458752) (884736) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitY3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (720896) (458752) (65536) (65536) (458752) (851968) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_16 t_21
private theorem c_22 : checkTwoVarTree true (655360) (458752) (131072) (65536) (458752) (851968) (65536) (65536) t_22 = true := combine_splitX2 (by decide) c_16 c_21
private def t_23 : TwoVarTree := .splitY2 t_15 t_22
private theorem c_23 : checkTwoVarTree true (655360) (393216) (131072) (131072) (458752) (851968) (65536) (65536) t_23 = true := combine_splitY2 (by decide) c_15 c_22
private def t_24 : TwoVarTree := .splitX3 t_14 t_23
private theorem c_24 : checkTwoVarTree true (655360) (393216) (131072) (131072) (393216) (851968) (131072) (65536) t_24 = true := combine_splitX3 (by decide) c_14 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (655360) (393216) (131072) (131072) (393216) (983040) (131072) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (655360) (393216) (131072) (131072) (393216) (917504) (131072) (131072) t_26 = true := combine_splitY3 (by decide) c_24 c_25

def s3_tree_176 : TwoVarTree := t_26
theorem s3_cert_176 : checkTwoVarTree true (655360) (393216) (131072) (131072) (393216) (917504) (131072) (131072) s3_tree_176 = true := c_26

end DualSmale
