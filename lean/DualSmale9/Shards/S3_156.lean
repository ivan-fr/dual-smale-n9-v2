import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (262144) (262144) (262144) (262144) (-786432) (262144) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-917504) (131072) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.splitY3 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨35,-44⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_2 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-917504) (131072) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨204,4⟩ ⟨2,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_3 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-917504) (131072) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_4 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-917504) (65536) (131072) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨64,0⟩ ⟨53,-36⟩ ⟨0,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_5 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-917504) (196608) (131072) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-917504) (131072) (131072) (131072) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨107,86⟩ ⟨128,-8⟩ ⟨0,0⟩ 3)) (.leaf ⟨103,76⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨81,91⟩ ⟨128,8⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,-20⟩ ⟨91,-100⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨101,-79⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 3)))
private theorem c_7 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-983040) (65536) (65536) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_8 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-851968) (65536) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-917504) (65536) (131072) (65536) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨78,75⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨91,-90⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_10 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-983040) (196608) (65536) (65536) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨51,-39⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨102,-77⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨32,0⟩ ⟨25,-20⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨32,0⟩ ⟨25,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨55,33⟩ ⟨124,0⟩ ⟨0,0⟩ 2))))
private theorem c_11 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-983040) (196608) (65536) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-983040) (196608) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨25,-18⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-851968) (196608) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-917504) (196608) (131072) (65536) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_9 t_14
private theorem c_15 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-917504) (131072) (131072) (131072) t_15 = true := combine_splitY3 (by decide) c_9 c_14
private def t_16 : TwoVarTree := .splitY2 t_6 t_15
private theorem c_16 : checkTwoVarTree true (851968) (458752) (65536) (65536) (-917504) (131072) (131072) (131072) t_16 = true := combine_splitY2 (by decide) c_6 c_15
private def t_17 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨117,52⟩ ⟨80,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨128,-12⟩ ⟨111,-63⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨128,0⟩ ⟨117,-51⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨107,-70⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨96,-85⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))
private theorem c_17 : checkTwoVarTree true (983040) (458752) (65536) (65536) (-917504) (131072) (131072) (131072) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (917504) (458752) (131072) (65536) (-917504) (131072) (131072) (131072) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_3 t_18
private theorem c_19 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-917504) (131072) (131072) (131072) t_19 = true := combine_splitY2 (by decide) c_3 c_18
private def t_20 : TwoVarTree := .splitX2 t_2 t_19
private theorem c_20 : checkTwoVarTree true (786432) (393216) (262144) (131072) (-917504) (131072) (131072) (131072) t_20 = true := combine_splitX2 (by decide) c_2 c_19
private def t_21 : TwoVarTree := .splitY2 t_1 t_20
private theorem c_21 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-917504) (131072) (131072) (131072) t_21 = true := combine_splitY2 (by decide) c_1 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-655360) (131072) (131072) (131072) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-786432) (131072) (262144) (131072) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨204,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 4)))))
private theorem c_24 : checkTwoVarTree true (786432) (131072) (262144) (131072) (-917504) (393216) (131072) (131072) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))))))
private theorem c_25 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-917504) (327680) (131072) (65536) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-983040) (458752) (65536) (65536) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) .skip))
private theorem c_27 : checkTwoVarTree true (655360) (327680) (131072) (65536) (-851968) (458752) (65536) (65536) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))) (.splitY3 (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,12⟩ ⟨105,-98⟩ ⟨0,0⟩ 4) .skip))) (.leaf ⟨128,0⟩ ⟨21,-24⟩ ⟨0,0⟩ 1)))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))))
private theorem c_28 : checkTwoVarTree true (655360) (458752) (131072) (65536) (-851968) (458752) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-851968) (458752) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-917504) (458752) (131072) (65536) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (655360) (393216) (131072) (131072) (-917504) (393216) (131072) (131072) t_31 = true := combine_splitY3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨176,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 6)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_32 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-917504) (327680) (131072) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨128,0⟩ ⟨115,-56⟩ ⟨0,0⟩ 5) (.leaf ⟨10,5⟩ ⟨184,12⟩ ⟨0,0⟩ 2))))
private theorem c_33 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-983040) (458752) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨152,0⟩ ⟨132,-55⟩ ⟨0,0⟩ 5) (.leaf ⟨12,5⟩ ⟨184,0⟩ ⟨0,0⟩ 2))))
private theorem c_34 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-851968) (458752) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-917504) (458752) (131072) (65536) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY3 t_32 t_35
private theorem c_36 : checkTwoVarTree true (917504) (327680) (131072) (65536) (-917504) (393216) (131072) (131072) t_36 = true := combine_splitY3 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨104,-75⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨52,-37⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨105,-74⟩ ⟨0,0⟩ 8))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_37 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-917504) (327680) (131072) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨43,24⟩ ⟨160,0⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨22,13⟩ ⟨100,0⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨22,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2))))))
private theorem c_38 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-983040) (458752) (65536) (65536) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨99,-81⟩ ⟨0,0⟩ 3))) (.leaf ⟨64,0⟩ ⟨49,-41⟩ ⟨0,0⟩ 3))))
private theorem c_39 : checkTwoVarTree true (819200) (425984) (32768) (32768) (-851968) (458752) (65536) (65536) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨92,0⟩ ⟨159,-86⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨34,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨27,12⟩ ⟨118,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨124,0⟩ ⟨124,-69⟩ ⟨0,0⟩ 1))) (.splitY3 (.leaf ⟨72,-4⟩ ⟨149,-89⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨16,13⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨22,13⟩ ⟨124,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨65,38⟩ ⟨120,0⟩ ⟨0,0⟩ 1))))
private theorem c_40 : checkTwoVarTree true (884736) (425984) (32768) (32768) (-851968) (458752) (65536) (65536) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-851968) (458752) (65536) (65536) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_38 t_41
private theorem c_42 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-917504) (458752) (131072) (65536) t_42 = true := combine_splitX3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitY3 t_37 t_42
private theorem c_43 : checkTwoVarTree true (851968) (425984) (65536) (32768) (-917504) (393216) (131072) (131072) t_43 = true := combine_splitY3 (by decide) c_37 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨74,55⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨89,-92⟩ ⟨0,0⟩ 6) (.leaf ⟨43,54⟩ ⟨112,14⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨65,69⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_44 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-983040) (327680) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨102,-77⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨102,-77⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨21,15⟩ ⟨112,16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨34,41⟩ ⟨128,12⟩ ⟨0,0⟩ 3) (.leaf ⟨21,17⟩ ⟨98,16⟩ ⟨0,0⟩ 2))))
private theorem c_45 : checkTwoVarTree true (884736) (475136) (32768) (16384) (-983040) (327680) (65536) (65536) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨100,-79⟩ ⟨0,0⟩ 7) (.leaf ⟨43,30⟩ ⟨152,0⟩ ⟨0,0⟩ 7)) (.splitX3 (.splitX2 .skip (.leaf ⟨22,15⟩ ⟨128,8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨31,30⟩ ⟨128,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨22,15⟩ ⟨104,0⟩ ⟨0,0⟩ 2))))
private theorem c_46 : checkTwoVarTree true (884736) (507904) (32768) (16384) (-983040) (327680) (65536) (65536) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-983040) (327680) (65536) (65536) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-983040) (327680) (65536) (65536) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨81,49⟩ ⟨132,0⟩ ⟨0,0⟩ 2))
private theorem c_49 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-851968) (327680) (65536) (65536) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-917504) (327680) (131072) (65536) t_50 = true := combine_splitX3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨80,16⟩ ⟨141,-118⟩ ⟨0,0⟩ 6)))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨72,8⟩ ⟨173,-134⟩ ⟨0,0⟩ 4) (.leaf ⟨21,11⟩ ⟨116,0⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨10,7⟩ ⟨76,8⟩ ⟨0,0⟩ 2)))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨64,0⟩ ⟨163,-165⟩ ⟨0,0⟩ 3) (.leaf ⟨22,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitX3 .skip (.splitX2 (.leaf ⟨17,17⟩ ⟨112,6⟩ ⟨0,0⟩ 4) (.leaf ⟨11,7⟩ ⟨80,0⟩ ⟨0,0⟩ 2))))))
private theorem c_51 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-983040) (458752) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨48,33⟩ ⟨76,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨64,0⟩ ⟨49,-41⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨98,-83⟩ ⟨0,0⟩ 5))) (.leaf ⟨128,0⟩ ⟨96,-85⟩ ⟨0,0⟩ 3)))
private theorem c_52 : checkTwoVarTree true (819200) (475136) (32768) (16384) (-851968) (458752) (65536) (65536) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨128,0⟩ ⟨91,-90⟩ ⟨0,0⟩ 3) (.leaf ⟨80,0⟩ ⟨135,-141⟩ ⟨0,0⟩ 4)) (.leaf ⟨57,44⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨91,-90⟩ ⟨0,0⟩ 6) .skip)) (.splitY2 (.leaf ⟨45,44⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨13,15⟩ ⟨56,4⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨36,-53⟩ ⟨0,0⟩ 4)))) (.leaf ⟨128,0⟩ ⟨94,-87⟩ ⟨0,0⟩ 3)))
private theorem c_53 : checkTwoVarTree true (819200) (507904) (32768) (16384) (-851968) (458752) (65536) (65536) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (819200) (491520) (32768) (32768) (-851968) (458752) (65536) (65536) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨37,29⟩ ⟨128,16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨28,-1⟩ ⟨72,-81⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨84,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨54,33⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨22,15⟩ ⟨92,8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨18,15⟩ ⟨112,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨13,7⟩ ⟨88,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨9,5⟩ ⟨26,0⟩ ⟨0,0⟩ 2))))
private theorem c_55 : checkTwoVarTree true (884736) (491520) (32768) (32768) (-851968) (458752) (65536) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-851968) (458752) (65536) (65536) t_56 = true := combine_splitX2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_51 t_56
private theorem c_57 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-917504) (458752) (131072) (65536) t_57 = true := combine_splitX3 (by decide) c_51 c_56
private def t_58 : TwoVarTree := .splitY3 t_50 t_57
private theorem c_58 : checkTwoVarTree true (851968) (491520) (65536) (32768) (-917504) (393216) (131072) (131072) t_58 = true := combine_splitY3 (by decide) c_50 c_57
private def t_59 : TwoVarTree := .splitY2 t_43 t_58
private theorem c_59 : checkTwoVarTree true (851968) (458752) (65536) (65536) (-917504) (393216) (131072) (131072) t_59 = true := combine_splitY2 (by decide) c_43 c_58
private def t_60 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨29,13⟩ ⟨48,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨128,0⟩ ⟨114,-59⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨58,25⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.leaf ⟨29,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitY2 (.leaf ⟨58,25⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨58,27⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_60 : checkTwoVarTree true (983040) (425984) (65536) (32768) (-917504) (393216) (131072) (131072) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,7⟩ ⟨192,0⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨128,0⟩ ⟨111,-64⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,7⟩ ⟨192,0⟩ ⟨0,0⟩ 2)) .skip) (.splitX2 (.splitY2 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,7⟩ ⟨192,0⟩ ⟨0,0⟩ 2)) .skip)))
private theorem c_61 : checkTwoVarTree true (983040) (491520) (65536) (32768) (-917504) (393216) (131072) (131072) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (983040) (458752) (65536) (65536) (-917504) (393216) (131072) (131072) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (917504) (458752) (131072) (65536) (-917504) (393216) (131072) (131072) t_63 = true := combine_splitX2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := .splitY2 t_36 t_63
private theorem c_64 : checkTwoVarTree true (917504) (393216) (131072) (131072) (-917504) (393216) (131072) (131072) t_64 = true := combine_splitY2 (by decide) c_36 c_63
private def t_65 : TwoVarTree := .splitX2 t_31 t_64
private theorem c_65 : checkTwoVarTree true (786432) (393216) (262144) (131072) (-917504) (393216) (131072) (131072) t_65 = true := combine_splitX2 (by decide) c_31 c_64
private def t_66 : TwoVarTree := .splitY2 t_24 t_65
private theorem c_66 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-917504) (393216) (131072) (131072) t_66 = true := combine_splitY2 (by decide) c_24 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip))))
private theorem c_67 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-655360) (393216) (131072) (131072) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-786432) (393216) (262144) (131072) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_23 t_68
private theorem c_69 : checkTwoVarTree true (786432) (262144) (262144) (262144) (-786432) (262144) (262144) (262144) t_69 = true := combine_splitY3 (by decide) c_23 c_68
private def t_70 : TwoVarTree := .splitX2 t_0 t_69
private theorem c_70 : checkTwoVarTree true (524288) (262144) (524288) (262144) (-786432) (262144) (262144) (262144) t_70 = true := combine_splitX2 (by decide) c_0 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (524288) (262144) (524288) (262144) (-262144) (262144) (262144) (262144) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (524288) (262144) (524288) (262144) (-524288) (262144) (524288) (262144) t_72 = true := combine_splitX3 (by decide) c_70 c_71

def s3_tree_156 : TwoVarTree := t_72
theorem s3_cert_156 : checkTwoVarTree true (524288) (262144) (524288) (262144) (-524288) (262144) (524288) (262144) s3_tree_156 = true := c_72

end DualSmale
