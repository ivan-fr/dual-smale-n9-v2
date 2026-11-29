import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (131072) (131072) (131072) (655360) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (917504) (131072) (131072) (131072) (589824) (589824) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-1⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) .skip)
private theorem c_2 : checkTwoVarTree true (917504) (65536) (131072) (65536) (720896) (589824) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-1⟩ 2) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 4)))))
private theorem c_3 : checkTwoVarTree true (917504) (196608) (131072) (65536) (720896) (589824) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (917504) (131072) (131072) (131072) (720896) (589824) (65536) (65536) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (917504) (131072) (131072) (131072) (655360) (589824) (131072) (65536) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) .skip) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨5,-6⟩ 3))) (.splitY3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)))))
private theorem c_6 : checkTwoVarTree true (917504) (131072) (131072) (131072) (589824) (720896) (65536) (65536) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨68,0⟩ ⟨0,0⟩ ⟨3,-3⟩ 3) .skip) .skip) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨68,0⟩ ⟨0,0⟩ ⟨3,-3⟩ 4) .skip) .skip) (.splitY3 (.splitX3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 3) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 3)) .skip))) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-4⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.splitY2 .skip (.splitX2 .skip .skip)) (.splitY2 .skip (.splitX2 .skip .skip)))))))
private theorem c_7 : checkTwoVarTree true (917504) (131072) (131072) (131072) (720896) (720896) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (917504) (131072) (131072) (131072) (655360) (720896) (131072) (65536) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY3 t_5 t_8
private theorem c_9 : checkTwoVarTree true (917504) (131072) (131072) (131072) (655360) (655360) (131072) (131072) t_9 = true := combine_splitY3 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX2 t_0 t_9
private theorem c_10 : checkTwoVarTree true (786432) (131072) (262144) (131072) (655360) (655360) (131072) (131072) t_10 = true := combine_splitX2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨208,0⟩ ⟨0,0⟩ ⟨3,-3⟩ 3) (.leaf ⟨208,0⟩ ⟨0,0⟩ ⟨3,-3⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-1⟩ 4) (.splitX2 .skip (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-1⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨148,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 3) .skip))))))
private theorem c_11 : checkTwoVarTree true (655360) (393216) (131072) (131072) (655360) (589824) (131072) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨117,-51⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨114,-57⟩ ⟨0,0⟩ 2))))
private theorem c_12 : checkTwoVarTree true (917504) (393216) (131072) (131072) (589824) (589824) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY3 (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-1⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 3))))
private theorem c_13 : checkTwoVarTree true (851968) (327680) (65536) (65536) (720896) (589824) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 3)))))
private theorem c_14 : checkTwoVarTree true (983040) (327680) (65536) (65536) (720896) (589824) (65536) (65536) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (917504) (327680) (131072) (65536) (720896) (589824) (65536) (65536) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨204,-4⟩ ⟨8,-5⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 2) (.splitX2 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))))
private theorem c_16 : checkTwoVarTree true (851968) (458752) (65536) (65536) (720896) (589824) (65536) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨114,-57⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))) .skip))
private theorem c_17 : checkTwoVarTree true (983040) (458752) (65536) (65536) (720896) (589824) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (917504) (458752) (131072) (65536) (720896) (589824) (65536) (65536) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (917504) (393216) (131072) (131072) (720896) (589824) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitX3 t_12 t_19
private theorem c_20 : checkTwoVarTree true (917504) (393216) (131072) (131072) (655360) (589824) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .splitX2 t_11 t_20
private theorem c_21 : checkTwoVarTree true (786432) (393216) (262144) (131072) (655360) (589824) (131072) (65536) t_21 = true := combine_splitX2 (by decide) c_11 c_20
private def t_22 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨148,0⟩ ⟨0,0⟩ ⟨1,-2⟩ 2) .skip))
private theorem c_22 : checkTwoVarTree true (655360) (327680) (131072) (65536) (589824) (720896) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨192,-16⟩ ⟨0,0⟩ ⟨7,-12⟩ 2) (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-12⟩ 1) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))))
private theorem c_23 : checkTwoVarTree true (655360) (458752) (131072) (65536) (589824) (688128) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨88,0⟩ ⟨0,0⟩ ⟨8,-13⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-47⟩ 3) (.leaf ⟨84,0⟩ ⟨0,0⟩ ⟨17,-26⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨47,66⟩ ⟨0,0⟩ ⟨48,-2⟩ 2) (.leaf ⟨95,134⟩ ⟨0,0⟩ ⟨112,0⟩ 3))))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨137,163⟩ ⟨0,0⟩ ⟨96,0⟩ 2) .skip))) .skip)))
private theorem c_24 : checkTwoVarTree true (655360) (458752) (131072) (65536) (589824) (753664) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (655360) (458752) (131072) (65536) (589824) (720896) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (655360) (393216) (131072) (131072) (589824) (720896) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨78,0⟩ ⟨0,0⟩ ⟨9,-11⟩ 4))) .skip) .skip))) .skip)
private theorem c_27 : checkTwoVarTree true (655360) (393216) (131072) (131072) (720896) (720896) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (655360) (393216) (131072) (131072) (655360) (720896) (131072) (65536) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨5,-6⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))))
private theorem c_29 : checkTwoVarTree true (851968) (327680) (65536) (65536) (589824) (720896) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (983040) (327680) (65536) (65536) (589824) (720896) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (917504) (327680) (131072) (65536) (589824) (720896) (65536) (65536) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨204,-4⟩ ⟨8,-5⟩ ⟨0,0⟩ 3))
private theorem c_32 : checkTwoVarTree true (851968) (458752) (65536) (65536) (589824) (688128) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.leaf ⟨204,4⟩ ⟨5,-3⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨39,-4⟩ ⟨0,0⟩ ⟨2,-3⟩ 3) (.splitX3 (.leaf ⟨118,-4⟩ ⟨0,0⟩ ⟨15,-24⟩ 2) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨200,-12⟩ ⟨6,-3⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨200,-16⟩ ⟨0,0⟩ ⟨8,-11⟩ 2) (.leaf ⟨144,-16⟩ ⟨0,0⟩ ⟨14,-23⟩ 4))))))
private theorem c_33 : checkTwoVarTree true (851968) (425984) (65536) (32768) (589824) (753664) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨12,-9⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨144,-16⟩ ⟨64,-55⟩ ⟨0,0⟩ 2) (.leaf ⟨128,4⟩ ⟨48,-31⟩ ⟨0,0⟩ 2))) (.leaf ⟨106,63⟩ ⟨24,0⟩ ⟨0,0⟩ 3))
private theorem c_34 : checkTwoVarTree true (851968) (491520) (65536) (32768) (557056) (753664) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨18,-25⟩ 2) (.leaf ⟨144,-12⟩ ⟨0,0⟩ ⟨26,-41⟩ 3)) (.leaf ⟨176,-8⟩ ⟨24,-15⟩ ⟨0,0⟩ 4))
private theorem c_35 : checkTwoVarTree true (851968) (491520) (65536) (32768) (622592) (737280) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨44,-69⟩ 5) (.splitY3 (.leaf ⟨57,73⟩ ⟨0,0⟩ ⟨48,0⟩ 6) (.leaf ⟨81,99⟩ ⟨0,0⟩ ⟨128,0⟩ 2))) (.splitX3 (.leaf ⟨64,0⟩ ⟨21,-13⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨64,0⟩ ⟨21,-13⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨136,-24⟩ ⟨0,0⟩ ⟨24,-41⟩ 5) (.leaf ⟨128,0⟩ ⟨61,-46⟩ ⟨0,0⟩ 4)))))
private theorem c_36 : checkTwoVarTree true (851968) (491520) (65536) (32768) (622592) (770048) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (851968) (491520) (65536) (32768) (622592) (753664) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitX3 t_34 t_37
private theorem c_38 : checkTwoVarTree true (851968) (491520) (65536) (32768) (589824) (753664) (65536) (32768) t_38 = true := combine_splitX3 (by decide) c_34 c_37
private def t_39 : TwoVarTree := .splitY2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (851968) (458752) (65536) (65536) (589824) (753664) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := .splitY3 t_32 t_39
private theorem c_40 : checkTwoVarTree true (851968) (458752) (65536) (65536) (589824) (720896) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_32 c_39
private def t_41 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_41 : checkTwoVarTree true (983040) (425984) (65536) (32768) (589824) (720896) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨80,-8⟩ ⟨11,-7⟩ ⟨0,0⟩ 2) .skip)))) (.splitY3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_42 : checkTwoVarTree true (983040) (491520) (65536) (32768) (589824) (720896) (65536) (65536) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (983040) (458752) (65536) (65536) (589824) (720896) (65536) (65536) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (917504) (458752) (131072) (65536) (589824) (720896) (65536) (65536) t_44 = true := combine_splitX2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY2 t_31 t_44
private theorem c_45 : checkTwoVarTree true (917504) (393216) (131072) (131072) (589824) (720896) (65536) (65536) t_45 = true := combine_splitY2 (by decide) c_31 c_44
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)) (.splitY3 (.splitY2 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 4) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 3)))))
private theorem c_46 : checkTwoVarTree true (851968) (327680) (65536) (65536) (720896) (688128) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 3))
private theorem c_47 : checkTwoVarTree true (983040) (327680) (65536) (65536) (688128) (688128) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 3) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨15,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitY2 .skip (.leaf ⟨15,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_48 : checkTwoVarTree true (983040) (294912) (65536) (32768) (753664) (671744) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.leaf ⟨184,-4⟩ ⟨10,-5⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨11,5⟩ ⟨176,4⟩ ⟨0,0⟩ 3) (.leaf ⟨6,3⟩ ⟨184,4⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨6,3⟩ ⟨184,4⟩ ⟨0,0⟩ 3)))))
private theorem c_49 : checkTwoVarTree true (983040) (360448) (65536) (32768) (753664) (671744) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (983040) (327680) (65536) (65536) (753664) (671744) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 5) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) .skip)))))
private theorem c_51 : checkTwoVarTree true (983040) (294912) (65536) (32768) (753664) (704512) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_52 : checkTwoVarTree true (950272) (360448) (32768) (32768) (753664) (704512) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨11,5⟩ ⟨176,4⟩ ⟨0,0⟩ 3) (.leaf ⟨6,3⟩ ⟨184,4⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,3⟩ ⟨184,4⟩ ⟨0,0⟩ 3)))
private theorem c_53 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (737280) (704512) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2) .skip)))
private theorem c_54 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (770048) (704512) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (753664) (704512) (32768) (16384) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (983040) (360448) (65536) (32768) (753664) (704512) (32768) (16384) t_56 = true := combine_splitX2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY2 t_51 t_56
private theorem c_57 : checkTwoVarTree true (983040) (327680) (65536) (65536) (753664) (704512) (32768) (16384) t_57 = true := combine_splitY2 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .splitY3 t_50 t_57
private theorem c_58 : checkTwoVarTree true (983040) (327680) (65536) (65536) (753664) (688128) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_50 c_57
private def t_59 : TwoVarTree := .splitX3 t_47 t_58
private theorem c_59 : checkTwoVarTree true (983040) (327680) (65536) (65536) (720896) (688128) (65536) (32768) t_59 = true := combine_splitX3 (by decide) c_47 c_58
private def t_60 : TwoVarTree := .splitX2 t_46 t_59
private theorem c_60 : checkTwoVarTree true (917504) (327680) (131072) (65536) (720896) (688128) (65536) (32768) t_60 = true := combine_splitX2 (by decide) c_46 c_59
private def t_61 : TwoVarTree := (.leaf ⟨204,-4⟩ ⟨8,-5⟩ ⟨0,0⟩ 6)
private theorem c_61 : checkTwoVarTree true (851968) (458752) (65536) (65536) (688128) (671744) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨200,-16⟩ ⟨0,0⟩ ⟨5,-7⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨9,-11⟩ 2) (.splitY3 (.leaf ⟨184,-8⟩ ⟨0,0⟩ ⟨19,-21⟩ 2) (.leaf ⟨176,-8⟩ ⟨0,0⟩ ⟨33,-37⟩ 6))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨9,-10⟩ 7)))))
private theorem c_62 : checkTwoVarTree true (851968) (458752) (65536) (65536) (688128) (704512) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (851968) (458752) (65536) (65536) (688128) (688128) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 .skip (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 3))
private theorem c_64 : checkTwoVarTree true (851968) (425984) (65536) (32768) (753664) (671744) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨5,-5⟩ 7) (.splitY3 (.splitY2 .skip (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨10,-9⟩ 6)) .skip)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitY3 (.leaf ⟨136,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 3) (.splitY2 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨6,-5⟩ 2) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leaf ⟨160,-8⟩ ⟨11,-7⟩ ⟨0,0⟩ 3))))))
private theorem c_65 : checkTwoVarTree true (851968) (491520) (65536) (32768) (753664) (671744) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (851968) (458752) (65536) (65536) (753664) (671744) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 3)))
private theorem c_67 : checkTwoVarTree true (851968) (425984) (65536) (32768) (753664) (704512) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨93,88⟩ ⟨0,0⟩ ⟨128,0⟩ 6) .skip) .skip)
private theorem c_68 : checkTwoVarTree true (819200) (491520) (32768) (32768) (753664) (704512) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨200,-16⟩ ⟨0,0⟩ ⟨17,-20⟩ 3) (.leaf ⟨160,-8⟩ ⟨11,-7⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨184,-16⟩ ⟨0,0⟩ ⟨17,-20⟩ 5) (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨4,-5⟩ 5)) (.splitX2 (.leaf ⟨92,89⟩ ⟨0,0⟩ ⟨38,0⟩ 7) (.leaf ⟨64,0⟩ ⟨11,-7⟩ ⟨0,0⟩ 4))))
private theorem c_69 : checkTwoVarTree true (884736) (491520) (32768) (32768) (737280) (704512) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨11,-10⟩ 2)) (.splitX2 (.leaf ⟨95,86⟩ ⟨0,0⟩ ⟨44,0⟩ 2) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.splitX2 .skip (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨90,-91⟩ 2))))
private theorem c_70 : checkTwoVarTree true (884736) (491520) (32768) (32768) (770048) (704512) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (884736) (491520) (32768) (32768) (753664) (704512) (32768) (16384) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (851968) (491520) (65536) (32768) (753664) (704512) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := .splitY2 t_67 t_72
private theorem c_73 : checkTwoVarTree true (851968) (458752) (65536) (65536) (753664) (704512) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_67 c_72
private def t_74 : TwoVarTree := .splitY3 t_66 t_73
private theorem c_74 : checkTwoVarTree true (851968) (458752) (65536) (65536) (753664) (688128) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_66 c_73
private def t_75 : TwoVarTree := .splitX3 t_63 t_74
private theorem c_75 : checkTwoVarTree true (851968) (458752) (65536) (65536) (720896) (688128) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_63 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_76 : checkTwoVarTree true (983040) (458752) (65536) (65536) (688128) (688128) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) .skip)))) .skip))
private theorem c_77 : checkTwoVarTree true (983040) (458752) (65536) (65536) (753664) (671744) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 5) .skip)
private theorem c_78 : checkTwoVarTree true (983040) (425984) (65536) (32768) (753664) (704512) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_79 : checkTwoVarTree true (950272) (491520) (32768) (32768) (737280) (704512) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_80 : checkTwoVarTree true (950272) (491520) (32768) (32768) (770048) (704512) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (950272) (491520) (32768) (32768) (753664) (704512) (32768) (16384) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (753664) (704512) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (983040) (491520) (65536) (32768) (753664) (704512) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_78 t_83
private theorem c_84 : checkTwoVarTree true (983040) (458752) (65536) (65536) (753664) (704512) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_78 c_83
private def t_85 : TwoVarTree := .splitY3 t_77 t_84
private theorem c_85 : checkTwoVarTree true (983040) (458752) (65536) (65536) (753664) (688128) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_77 c_84
private def t_86 : TwoVarTree := .splitX3 t_76 t_85
private theorem c_86 : checkTwoVarTree true (983040) (458752) (65536) (65536) (720896) (688128) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_76 c_85
private def t_87 : TwoVarTree := .splitX2 t_75 t_86
private theorem c_87 : checkTwoVarTree true (917504) (458752) (131072) (65536) (720896) (688128) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_75 c_86
private def t_88 : TwoVarTree := .splitY2 t_60 t_87
private theorem c_88 : checkTwoVarTree true (917504) (393216) (131072) (131072) (720896) (688128) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_60 c_87
private def t_89 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨10,-11⟩ 3)) (.splitY3 (.splitX2 .skip (.leaf ⟨200,0⟩ ⟨0,0⟩ ⟨10,-11⟩ 3)) .skip)) .skip)
private theorem c_89 : checkTwoVarTree true (851968) (327680) (65536) (65536) (720896) (753664) (65536) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 4) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 (.leaf ⟨128,0⟩ ⟨14,-5⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_90 : checkTwoVarTree true (983040) (327680) (65536) (65536) (688128) (753664) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 .skip (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨11,11⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) .skip) .skip))))
private theorem c_91 : checkTwoVarTree true (983040) (294912) (65536) (32768) (753664) (737280) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 4))) .skip))
private theorem c_92 : checkTwoVarTree true (950272) (360448) (32768) (32768) (753664) (737280) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨6,3⟩ ⟨184,4⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 3) .skip) (.leaf ⟨6,3⟩ ⟨184,4⟩ ⟨0,0⟩ 8))) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨7,-3⟩ 2) .skip)) .skip))
private theorem c_93 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (753664) (737280) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (983040) (360448) (65536) (32768) (753664) (737280) (32768) (16384) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_91 t_94
private theorem c_95 : checkTwoVarTree true (983040) (327680) (65536) (65536) (753664) (737280) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨89,-92⟩ 4) .skip)) .skip)) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨89,-92⟩ 1) .skip) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨11,11⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 2) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,-7⟩ 2) .skip)) .skip) .skip)))
private theorem c_96 : checkTwoVarTree true (983040) (327680) (65536) (65536) (753664) (770048) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (983040) (327680) (65536) (65536) (753664) (753664) (32768) (32768) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_90 t_97
private theorem c_98 : checkTwoVarTree true (983040) (327680) (65536) (65536) (720896) (753664) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_90 c_97
private def t_99 : TwoVarTree := .splitX2 t_89 t_98
private theorem c_99 : checkTwoVarTree true (917504) (327680) (131072) (65536) (720896) (753664) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_89 c_98
private def t_100 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨192,0⟩ ⟨0,0⟩ ⟨11,-11⟩ 2) (.splitY2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨9,-10⟩ 3) (.splitX2 .skip (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨9,-10⟩ 3))))))
private theorem c_100 : checkTwoVarTree true (851968) (425984) (65536) (32768) (688128) (737280) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨154,-8⟩ ⟨0,0⟩ ⟨31,-39⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨50,-63⟩ 2)) (.splitY3 (.leaf ⟨89,92⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip))
private theorem c_101 : checkTwoVarTree true (819200) (491520) (32768) (32768) (688128) (737280) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨112,-8⟩ ⟨11,-7⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨6,-7⟩ 3) (.leaf ⟨64,0⟩ ⟨19,-14⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨78,0⟩ ⟨0,0⟩ ⟨9,-10⟩ 2) (.leaf ⟨104,-8⟩ ⟨0,0⟩ ⟨4,-5⟩ 3)) (.leaf ⟨128,0⟩ ⟨38,-27⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-37⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨46,-59⟩ 3))))
private theorem c_102 : checkTwoVarTree true (884736) (491520) (32768) (32768) (688128) (737280) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (851968) (491520) (65536) (32768) (688128) (737280) (32768) (16384) t_103 = true := combine_splitX2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY2 t_100 t_103
private theorem c_104 : checkTwoVarTree true (851968) (458752) (65536) (65536) (688128) (737280) (32768) (16384) t_104 = true := combine_splitY2 (by decide) c_100 c_103
private def t_105 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨176,-16⟩ ⟨0,0⟩ ⟨8,-11⟩ 2) (.leaf ⟨168,-12⟩ ⟨0,0⟩ ⟨17,-22⟩ 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-22⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-39⟩ 5))) (.splitY3 (.leaf ⟨87,94⟩ ⟨0,0⟩ ⟨44,0⟩ 4) .skip)))
private theorem c_105 : checkTwoVarTree true (851968) (425984) (65536) (32768) (688128) (770048) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨85,96⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) .skip)
private theorem c_106 : checkTwoVarTree true (819200) (491520) (32768) (32768) (688128) (770048) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,-39⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,-62⟩ 2)) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,-63⟩ 3) (.splitX2 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨61,-42⟩ ⟨0,0⟩ 5))))
private theorem c_107 : checkTwoVarTree true (884736) (491520) (32768) (32768) (671744) (770048) (16384) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨23,-29⟩ 2))) (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨66,-89⟩ 4))
private theorem c_108 : checkTwoVarTree true (884736) (491520) (32768) (32768) (704512) (770048) (16384) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (884736) (491520) (32768) (32768) (688128) (770048) (32768) (16384) t_109 = true := combine_splitX3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX2 t_106 t_109
private theorem c_110 : checkTwoVarTree true (851968) (491520) (65536) (32768) (688128) (770048) (32768) (16384) t_110 = true := combine_splitX2 (by decide) c_106 c_109
private def t_111 : TwoVarTree := .splitY2 t_105 t_110
private theorem c_111 : checkTwoVarTree true (851968) (458752) (65536) (65536) (688128) (770048) (32768) (16384) t_111 = true := combine_splitY2 (by decide) c_105 c_110
private def t_112 : TwoVarTree := .splitY3 t_104 t_111
private theorem c_112 : checkTwoVarTree true (851968) (458752) (65536) (65536) (688128) (753664) (32768) (32768) t_112 = true := combine_splitY3 (by decide) c_104 c_111
private def t_113 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 6))) .skip) .skip)) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨91,90⟩ ⟨0,0⟩ ⟨38,0⟩ 4) (.splitX2 (.leafQ3 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,-17⟩ 3))) (.splitY2 (.leaf ⟨128,-12⟩ ⟨0,0⟩ ⟨29,-35⟩ 3) (.leaf ⟨90,91⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 3))) .skip)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 3))) .skip) .skip))))
private theorem c_113 : checkTwoVarTree true (851968) (458752) (65536) (65536) (753664) (753664) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (851968) (458752) (65536) (65536) (720896) (753664) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨57,29⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 6)))) .skip))
private theorem c_115 : checkTwoVarTree true (983040) (458752) (65536) (65536) (688128) (737280) (32768) (16384) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.leaf ⟨58,27⟩ ⟨64,0⟩ ⟨0,0⟩ 6)))
private theorem c_116 : checkTwoVarTree true (950272) (425984) (32768) (32768) (671744) (770048) (16384) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 6) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨86,-95⟩ 2) (.splitX3 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨7,3⟩ ⟨80,0⟩ 4))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨7,-3⟩ 2))))
private theorem c_117 : checkTwoVarTree true (950272) (425984) (32768) (32768) (704512) (770048) (16384) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX3 t_116 t_117
private theorem c_118 : checkTwoVarTree true (950272) (425984) (32768) (32768) (688128) (770048) (32768) (16384) t_118 = true := combine_splitX3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .skip
private theorem c_119 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (688128) (770048) (32768) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX2 t_118 t_119
private theorem c_120 : checkTwoVarTree true (983040) (425984) (65536) (32768) (688128) (770048) (32768) (16384) t_120 = true := combine_splitX2 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,-8⟩ ⟨22,-13⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨128,-8⟩ ⟨39,-23⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨57,29⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨14,-5⟩ 2) .skip)))) .skip)
private theorem c_121 : checkTwoVarTree true (983040) (491520) (65536) (32768) (688128) (770048) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (983040) (458752) (65536) (65536) (688128) (770048) (32768) (16384) t_122 = true := combine_splitY2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitY3 t_115 t_122
private theorem c_123 : checkTwoVarTree true (983040) (458752) (65536) (65536) (688128) (753664) (32768) (32768) t_123 = true := combine_splitY3 (by decide) c_115 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-11⟩ 3) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-5⟩ 3))) .skip)) .skip)
private theorem c_124 : checkTwoVarTree true (983040) (425984) (65536) (32768) (753664) (737280) (32768) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨11,-6⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨90,91⟩ ⟨0,0⟩ ⟨128,0⟩ 3) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 3) .skip)) .skip)) .skip)
private theorem c_125 : checkTwoVarTree true (983040) (491520) (65536) (32768) (753664) (737280) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (983040) (458752) (65536) (65536) (753664) (737280) (32768) (16384) t_126 = true := combine_splitY2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 7))) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 4) .skip)) .skip) .skip) .skip))
private theorem c_127 : checkTwoVarTree true (983040) (458752) (65536) (65536) (753664) (770048) (32768) (16384) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := .splitY3 t_126 t_127
private theorem c_128 : checkTwoVarTree true (983040) (458752) (65536) (65536) (753664) (753664) (32768) (32768) t_128 = true := combine_splitY3 (by decide) c_126 c_127
private def t_129 : TwoVarTree := .splitX3 t_123 t_128
private theorem c_129 : checkTwoVarTree true (983040) (458752) (65536) (65536) (720896) (753664) (65536) (32768) t_129 = true := combine_splitX3 (by decide) c_123 c_128
private def t_130 : TwoVarTree := .splitX2 t_114 t_129
private theorem c_130 : checkTwoVarTree true (917504) (458752) (131072) (65536) (720896) (753664) (65536) (32768) t_130 = true := combine_splitX2 (by decide) c_114 c_129
private def t_131 : TwoVarTree := .splitY2 t_99 t_130
private theorem c_131 : checkTwoVarTree true (917504) (393216) (131072) (131072) (720896) (753664) (65536) (32768) t_131 = true := combine_splitY2 (by decide) c_99 c_130
private def t_132 : TwoVarTree := .splitY3 t_88 t_131
private theorem c_132 : checkTwoVarTree true (917504) (393216) (131072) (131072) (720896) (720896) (65536) (65536) t_132 = true := combine_splitY3 (by decide) c_88 c_131
private def t_133 : TwoVarTree := .splitX3 t_45 t_132
private theorem c_133 : checkTwoVarTree true (917504) (393216) (131072) (131072) (655360) (720896) (131072) (65536) t_133 = true := combine_splitX3 (by decide) c_45 c_132
private def t_134 : TwoVarTree := .splitX2 t_28 t_133
private theorem c_134 : checkTwoVarTree true (786432) (393216) (262144) (131072) (655360) (720896) (131072) (65536) t_134 = true := combine_splitX2 (by decide) c_28 c_133
private def t_135 : TwoVarTree := .splitY3 t_21 t_134
private theorem c_135 : checkTwoVarTree true (786432) (393216) (262144) (131072) (655360) (655360) (131072) (131072) t_135 = true := combine_splitY3 (by decide) c_21 c_134
private def t_136 : TwoVarTree := .splitY2 t_10 t_135
private theorem c_136 : checkTwoVarTree true (786432) (262144) (262144) (262144) (655360) (655360) (131072) (131072) t_136 = true := combine_splitY2 (by decide) c_10 c_135

def s3_tree_180 : TwoVarTree := t_136
theorem s3_cert_180 : checkTwoVarTree true (786432) (262144) (262144) (262144) (655360) (655360) (131072) (131072) s3_tree_180 = true := c_136

end DualSmale
