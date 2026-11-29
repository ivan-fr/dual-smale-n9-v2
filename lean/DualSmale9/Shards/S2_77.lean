import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (524288) (262144) (524288) (262144) (262144) (-262144) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (262144) (262144) (262144) (262144) (786432) (-262144) (262144) (262144) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2)))) (.splitX3 .skip (.splitY2 (.leaf ⟨200,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 1) (.leaf ⟨200,-16⟩ ⟨1,-1⟩ ⟨0,0⟩ 1)))))
private theorem c_2 : checkTwoVarTree false (786432) (131072) (262144) (131072) (655360) (-393216) (131072) (131072) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨204,-20⟩ ⟨0,0⟩ ⟨1,0⟩ 2) (.leaf ⟨204,-20⟩ ⟨0,0⟩ ⟨1,0⟩ 2))) (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_3 : checkTwoVarTree false (655360) (393216) (131072) (131072) (655360) (-393216) (131072) (131072) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨114,-59⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_4 : checkTwoVarTree false (917504) (393216) (131072) (131072) (655360) (-458752) (131072) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 .skip (.splitY2 (.leaf ⟨200,-16⟩ ⟨2,-1⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨128,0⟩ ⟨117,-51⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨114,-57⟩ ⟨0,0⟩ 1)))))
private theorem c_5 : checkTwoVarTree false (917504) (393216) (131072) (131072) (655360) (-327680) (131072) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (917504) (393216) (131072) (131072) (655360) (-393216) (131072) (131072) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree false (786432) (393216) (262144) (131072) (655360) (-393216) (131072) (131072) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree false (786432) (262144) (262144) (262144) (655360) (-393216) (131072) (131072) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree false (655360) (131072) (131072) (131072) (917504) (-458752) (131072) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,8⟩ 3) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))))
private theorem c_10 : checkTwoVarTree false (917504) (131072) (131072) (131072) (851968) (-491520) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨6,3⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 .skip (.leaf ⟨184,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 4)))))
private theorem c_11 : checkTwoVarTree false (917504) (131072) (131072) (131072) (851968) (-425984) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (917504) (131072) (131072) (131072) (851968) (-458752) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip .skip)) (.splitY2 .skip (.splitX2 .skip .skip))) .skip))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip))) .skip))))
private theorem c_13 : checkTwoVarTree false (917504) (131072) (131072) (131072) (983040) (-458752) (65536) (65536) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX3 t_12 t_13
private theorem c_14 : checkTwoVarTree false (917504) (131072) (131072) (131072) (917504) (-458752) (131072) (65536) t_14 = true := combine_splitX3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX2 t_9 t_14
private theorem c_15 : checkTwoVarTree false (786432) (131072) (262144) (131072) (917504) (-458752) (131072) (65536) t_15 = true := combine_splitX2 (by decide) c_9 c_14
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 .skip (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 4))) (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨208,-4⟩ ⟨0,0⟩ ⟨2,1⟩ 3)))) .skip)
private theorem c_16 : checkTwoVarTree false (655360) (393216) (131072) (131072) (917504) (-458752) (131072) (65536) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 .skip (.leaf ⟨192,0⟩ ⟨0,0⟩ ⟨11,7⟩ 3)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨6,3⟩ 3)))
private theorem c_17 : checkTwoVarTree false (851968) (327680) (65536) (65536) (851968) (-458752) (65536) (65536) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,8⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨184,-4⟩ ⟨10,-5⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨121,-42⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY2 (.leaf ⟨14,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) .skip)))))
private theorem c_18 : checkTwoVarTree false (983040) (327680) (65536) (65536) (851968) (-491520) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 7) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_19 : checkTwoVarTree false (983040) (327680) (65536) (65536) (851968) (-425984) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY3 t_18 t_19
private theorem c_20 : checkTwoVarTree false (983040) (327680) (65536) (65536) (851968) (-458752) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_17 t_20
private theorem c_21 : checkTwoVarTree false (917504) (327680) (131072) (65536) (851968) (-458752) (65536) (65536) t_21 = true := combine_splitX2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨6,3⟩ 3)))
private theorem c_22 : checkTwoVarTree false (851968) (458752) (65536) (65536) (851968) (-458752) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 4)) (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_23 : checkTwoVarTree false (983040) (425984) (65536) (32768) (851968) (-458752) (65536) (65536) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨114,-57⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨113,-60⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨12,7⟩ ⟨184,0⟩ ⟨0,0⟩ 7) (.leaf ⟨128,0⟩ ⟨113,-60⟩ ⟨0,0⟩ 4)))) .skip)
private theorem c_24 : checkTwoVarTree false (983040) (491520) (65536) (32768) (851968) (-458752) (65536) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree false (983040) (458752) (65536) (65536) (851968) (-458752) (65536) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_22 t_25
private theorem c_26 : checkTwoVarTree false (917504) (458752) (131072) (65536) (851968) (-458752) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitY2 t_21 t_26
private theorem c_27 : checkTwoVarTree false (917504) (393216) (131072) (131072) (851968) (-458752) (65536) (65536) t_27 = true := combine_splitY2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .skip
private theorem c_28 : checkTwoVarTree false (851968) (327680) (65536) (65536) (983040) (-491520) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨113,60⟩ 2) .skip))) .skip)) (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨113,60⟩ 2)) .skip) (.splitY2 (.splitX3 (.splitX2 (.splitY3 .skip (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨10,11⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨10,11⟩ 2)) .skip)) .skip) .skip) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨5,6⟩ 2) .skip) .skip) .skip))))
private theorem c_29 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-507904) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨14,-7⟩ ⟨0,0⟩ ⟨144,0⟩ 3)) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) .skip))
private theorem c_30 : checkTwoVarTree false (983040) (294912) (65536) (32768) (950272) (-475136) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨114,59⟩ 2) .skip) (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,11⟩ 4))) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) .skip) .skip) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨14,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip) .skip) .skip)))
private theorem c_31 : checkTwoVarTree false (983040) (360448) (65536) (32768) (950272) (-475136) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-475136) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY3 t_29 t_32
private theorem c_33 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-491520) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := .skip
private theorem c_34 : checkTwoVarTree false (983040) (327680) (65536) (65536) (1015808) (-491520) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree false (983040) (327680) (65536) (65536) (983040) (-491520) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX2 t_28 t_35
private theorem c_36 : checkTwoVarTree false (917504) (327680) (131072) (65536) (983040) (-491520) (65536) (32768) t_36 = true := combine_splitX2 (by decide) c_28 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_37 : checkTwoVarTree false (851968) (458752) (65536) (65536) (983040) (-491520) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨113,60⟩ 4)) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) .skip) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨113,60⟩ 5)) .skip) .skip) (.splitX3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨83,-45⟩ ⟨0,0⟩ 4) .skip) (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨113,-60⟩ ⟨0,0⟩ 5) .skip) .skip)) .skip)) .skip)) .skip)
private theorem c_38 : checkTwoVarTree false (983040) (458752) (65536) (65536) (983040) (-491520) (65536) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (917504) (458752) (131072) (65536) (983040) (-491520) (65536) (32768) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-491520) (65536) (32768) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,3⟩ 5))) .skip)
private theorem c_41 : checkTwoVarTree false (851968) (327680) (65536) (65536) (983040) (-425984) (65536) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 6) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)))))
private theorem c_42 : checkTwoVarTree false (983040) (294912) (65536) (32768) (950272) (-442368) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 .skip (.leaf ⟨7,-3⟩ ⟨0,0⟩ ⟨112,0⟩ 4)) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 3)))))
private theorem c_43 : checkTwoVarTree false (950272) (360448) (32768) (32768) (950272) (-442368) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.leafQ3 3))) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_44 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (933888) (-442368) (16384) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,11⟩ 3) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)))
private theorem c_45 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (966656) (-442368) (16384) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (950272) (-442368) (32768) (16384) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_43 t_46
private theorem c_47 : checkTwoVarTree false (983040) (360448) (65536) (32768) (950272) (-442368) (32768) (16384) t_47 = true := combine_splitX2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitY2 t_42 t_47
private theorem c_48 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-442368) (32768) (16384) t_48 = true := combine_splitY2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := (.splitX2 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,3⟩ 4) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_49 : checkTwoVarTree false (983040) (294912) (65536) (32768) (950272) (-409600) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,3⟩ 4)
private theorem c_50 : checkTwoVarTree false (950272) (360448) (32768) (32768) (950272) (-409600) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leafQ3 5)) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_51 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (933888) (-409600) (16384) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip)))
private theorem c_52 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (966656) (-409600) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (950272) (-409600) (32768) (16384) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_50 t_53
private theorem c_54 : checkTwoVarTree false (983040) (360448) (65536) (32768) (950272) (-409600) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_50 c_53
private def t_55 : TwoVarTree := .splitY2 t_49 t_54
private theorem c_55 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-409600) (32768) (16384) t_55 = true := combine_splitY2 (by decide) c_49 c_54
private def t_56 : TwoVarTree := .splitY3 t_48 t_55
private theorem c_56 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-425984) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_48 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree false (983040) (327680) (65536) (65536) (1015808) (-425984) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree false (983040) (327680) (65536) (65536) (983040) (-425984) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_41 t_58
private theorem c_59 : checkTwoVarTree false (917504) (327680) (131072) (65536) (983040) (-425984) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_41 c_58
private def t_60 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,3⟩ 4) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,3⟩ 4))) .skip)
private theorem c_60 : checkTwoVarTree false (851968) (458752) (65536) (65536) (983040) (-425984) (65536) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_61 : checkTwoVarTree false (950272) (425984) (32768) (32768) (933888) (-442368) (16384) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨10,-11⟩ ⟨128,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨6,-3⟩ ⟨0,0⟩ ⟨44,0⟩ 4) .skip) (.splitX3 (.leaf ⟨0,0⟩ ⟨78,-101⟩ ⟨128,0⟩ 2) .skip)))
private theorem c_62 : checkTwoVarTree false (950272) (425984) (32768) (32768) (966656) (-450560) (16384) (8192) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨7,-3⟩ ⟨0,0⟩ ⟨112,0⟩ 4) (.leaf ⟨7,-3⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitX2 (.splitX3 (.leaf ⟨6,-3⟩ ⟨0,0⟩ ⟨64,0⟩ 4) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨5,6⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨4,5⟩ 3) .skip)) (.splitY2 (.leafQ3 6) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨4,5⟩ 4))) .skip)))
private theorem c_63 : checkTwoVarTree false (950272) (425984) (32768) (32768) (966656) (-434176) (16384) (8192) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree false (950272) (425984) (32768) (32768) (966656) (-442368) (16384) (16384) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX3 t_61 t_64
private theorem c_65 : checkTwoVarTree false (950272) (425984) (32768) (32768) (950272) (-442368) (32768) (16384) t_65 = true := combine_splitX3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .skip
private theorem c_66 : checkTwoVarTree false (1015808) (425984) (32768) (32768) (950272) (-442368) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (983040) (425984) (65536) (32768) (950272) (-442368) (32768) (16384) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨113,-60⟩ ⟨0,0⟩ 3) .skip) .skip)) .skip)
private theorem c_68 : checkTwoVarTree false (983040) (491520) (65536) (32768) (950272) (-442368) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree false (983040) (458752) (65536) (65536) (950272) (-442368) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 4) .skip) (.splitX3 (.splitY3 (.leafQ3 8) (.leafQ3 3)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_70 : checkTwoVarTree false (983040) (425984) (65536) (32768) (950272) (-409600) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip)))) .skip)
private theorem c_71 : checkTwoVarTree false (983040) (491520) (65536) (32768) (950272) (-409600) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitY2 t_70 t_71
private theorem c_72 : checkTwoVarTree false (983040) (458752) (65536) (65536) (950272) (-409600) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY3 t_69 t_72
private theorem c_73 : checkTwoVarTree false (983040) (458752) (65536) (65536) (950272) (-425984) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_69 c_72
private def t_74 : TwoVarTree := .skip
private theorem c_74 : checkTwoVarTree false (983040) (458752) (65536) (65536) (1015808) (-425984) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree false (983040) (458752) (65536) (65536) (983040) (-425984) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_60 t_75
private theorem c_76 : checkTwoVarTree false (917504) (458752) (131072) (65536) (983040) (-425984) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_60 c_75
private def t_77 : TwoVarTree := .splitY2 t_59 t_76
private theorem c_77 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-425984) (65536) (32768) t_77 = true := combine_splitY2 (by decide) c_59 c_76
private def t_78 : TwoVarTree := .splitY3 t_40 t_77
private theorem c_78 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-458752) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_40 c_77
private def t_79 : TwoVarTree := .splitX3 t_27 t_78
private theorem c_79 : checkTwoVarTree false (917504) (393216) (131072) (131072) (917504) (-458752) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_27 c_78
private def t_80 : TwoVarTree := .splitX2 t_16 t_79
private theorem c_80 : checkTwoVarTree false (786432) (393216) (262144) (131072) (917504) (-458752) (131072) (65536) t_80 = true := combine_splitX2 (by decide) c_16 c_79
private def t_81 : TwoVarTree := .splitY2 t_15 t_80
private theorem c_81 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-458752) (131072) (65536) t_81 = true := combine_splitY2 (by decide) c_15 c_80
private def t_82 : TwoVarTree := .skip
private theorem c_82 : checkTwoVarTree false (655360) (131072) (131072) (131072) (917504) (-327680) (131072) (65536) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨208,16⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) .skip) (.splitX2 (.splitY3 (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨208,16⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3))))
private theorem c_83 : checkTwoVarTree false (917504) (131072) (131072) (131072) (851968) (-327680) (65536) (65536) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8)) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨192,4⟩ ⟨0,0⟩ ⟨6,3⟩ 4) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 .skip .skip)) (.splitY2 .skip (.splitX2 .skip .skip)))))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitX3 (.splitY3 .skip (.leaf ⟨200,20⟩ ⟨0,0⟩ ⟨3,2⟩ 2)) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨7,3⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 .skip .skip)) .skip)))))
private theorem c_84 : checkTwoVarTree false (917504) (131072) (131072) (131072) (983040) (-327680) (65536) (65536) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree false (917504) (131072) (131072) (131072) (917504) (-327680) (131072) (65536) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX2 t_82 t_85
private theorem c_86 : checkTwoVarTree false (786432) (131072) (262144) (131072) (917504) (-327680) (131072) (65536) t_86 = true := combine_splitX2 (by decide) c_82 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 3)) (.splitX2 .skip (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 3))) .skip)
private theorem c_87 : checkTwoVarTree false (655360) (393216) (131072) (131072) (917504) (-327680) (131072) (65536) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨148,10⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨176,0⟩ ⟨11,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_88 : checkTwoVarTree false (917504) (327680) (131072) (65536) (851968) (-327680) (65536) (65536) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨114,-57⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨114,-57⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨113,-60⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_89 : checkTwoVarTree false (917504) (458752) (131072) (65536) (851968) (-327680) (65536) (65536) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (917504) (393216) (131072) (131072) (851968) (-327680) (65536) (65536) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,3⟩ 2))) (.splitY2 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,3⟩ 4) (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,3⟩ 3))) .skip)
private theorem c_91 : checkTwoVarTree false (851968) (327680) (65536) (65536) (983040) (-360448) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,3⟩ 6) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_92 : checkTwoVarTree false (983040) (294912) (65536) (32768) (950272) (-376832) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,3⟩ 4)
private theorem c_93 : checkTwoVarTree false (950272) (360448) (32768) (32768) (950272) (-376832) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_94 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (933888) (-376832) (16384) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leafQ3 3)) .skip))
private theorem c_95 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (966656) (-385024) (16384) (8192) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leafQ3 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leafQ3 4)) .skip))
private theorem c_96 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (966656) (-368640) (16384) (8192) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (966656) (-376832) (16384) (16384) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_94 t_97
private theorem c_98 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (950272) (-376832) (32768) (16384) t_98 = true := combine_splitX3 (by decide) c_94 c_97
private def t_99 : TwoVarTree := .splitX2 t_93 t_98
private theorem c_99 : checkTwoVarTree false (983040) (360448) (65536) (32768) (950272) (-376832) (32768) (16384) t_99 = true := combine_splitX2 (by decide) c_93 c_98
private def t_100 : TwoVarTree := .splitY2 t_92 t_99
private theorem c_100 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-376832) (32768) (16384) t_100 = true := combine_splitY2 (by decide) c_92 c_99
private def t_101 : TwoVarTree := (.splitX2 (.leaf ⟨192,4⟩ ⟨0,0⟩ ⟨6,3⟩ 3) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_101 : checkTwoVarTree false (983040) (294912) (65536) (32768) (950272) (-344064) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_102 : checkTwoVarTree false (950272) (360448) (32768) (32768) (950272) (-344064) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_103 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (933888) (-344064) (16384) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leafQ3 3) (.leafQ3 3))) .skip) (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 5)) .skip))
private theorem c_104 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (966656) (-352256) (16384) (8192) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 5) (.leafQ3 4)))) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_105 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (966656) (-335872) (16384) (8192) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY3 t_104 t_105
private theorem c_106 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (966656) (-344064) (16384) (16384) t_106 = true := combine_splitY3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitX3 t_103 t_106
private theorem c_107 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (950272) (-344064) (32768) (16384) t_107 = true := combine_splitX3 (by decide) c_103 c_106
private def t_108 : TwoVarTree := .splitX2 t_102 t_107
private theorem c_108 : checkTwoVarTree false (983040) (360448) (65536) (32768) (950272) (-344064) (32768) (16384) t_108 = true := combine_splitX2 (by decide) c_102 c_107
private def t_109 : TwoVarTree := .splitY2 t_101 t_108
private theorem c_109 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-344064) (32768) (16384) t_109 = true := combine_splitY2 (by decide) c_101 c_108
private def t_110 : TwoVarTree := .splitY3 t_100 t_109
private theorem c_110 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-360448) (32768) (32768) t_110 = true := combine_splitY3 (by decide) c_100 c_109
private def t_111 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 .skip (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip))) .skip)) (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨176,0⟩ 5) (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨176,0⟩ 5))) .skip) (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip))) .skip)))
private theorem c_111 : checkTwoVarTree false (983040) (327680) (65536) (65536) (1015808) (-376832) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,41⟩ 4))) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip))) .skip))
private theorem c_112 : checkTwoVarTree false (983040) (294912) (65536) (32768) (1015808) (-344064) (32768) (16384) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,41⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,41⟩ 3))) .skip)
private theorem c_113 : checkTwoVarTree false (950272) (360448) (32768) (32768) (1015808) (-344064) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 3)) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 5) .skip) .skip))) .skip)
private theorem c_114 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (1015808) (-344064) (32768) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX2 t_113 t_114
private theorem c_115 : checkTwoVarTree false (983040) (360448) (65536) (32768) (1015808) (-344064) (32768) (16384) t_115 = true := combine_splitX2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .splitY2 t_112 t_115
private theorem c_116 : checkTwoVarTree false (983040) (327680) (65536) (65536) (1015808) (-344064) (32768) (16384) t_116 = true := combine_splitY2 (by decide) c_112 c_115
private def t_117 : TwoVarTree := .splitY3 t_111 t_116
private theorem c_117 : checkTwoVarTree false (983040) (327680) (65536) (65536) (1015808) (-360448) (32768) (32768) t_117 = true := combine_splitY3 (by decide) c_111 c_116
private def t_118 : TwoVarTree := .splitX3 t_110 t_117
private theorem c_118 : checkTwoVarTree false (983040) (327680) (65536) (65536) (983040) (-360448) (65536) (32768) t_118 = true := combine_splitX3 (by decide) c_110 c_117
private def t_119 : TwoVarTree := .splitX2 t_91 t_118
private theorem c_119 : checkTwoVarTree false (917504) (327680) (131072) (65536) (983040) (-360448) (65536) (32768) t_119 = true := combine_splitX2 (by decide) c_91 c_118
private def t_120 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,3⟩ 5) (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,3⟩ 4)) (.splitY2 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,3⟩ 3) (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,3⟩ 3))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 .skip (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨176,0⟩ 3)) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨121,42⟩ 3) .skip)))))
private theorem c_120 : checkTwoVarTree false (851968) (458752) (65536) (65536) (983040) (-360448) (65536) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_121 : checkTwoVarTree false (983040) (425984) (65536) (32768) (950272) (-376832) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨38,27⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨38,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip)))) .skip)
private theorem c_122 : checkTwoVarTree false (983040) (491520) (65536) (32768) (950272) (-376832) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY2 t_121 t_122
private theorem c_123 : checkTwoVarTree false (983040) (458752) (65536) (65536) (950272) (-376832) (32768) (16384) t_123 = true := combine_splitY2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_124 : checkTwoVarTree false (983040) (425984) (65536) (32768) (950272) (-344064) (32768) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨11,7⟩ ⟨176,16⟩ ⟨0,0⟩ 3) (.splitY3 (.leafQ3 2) (.leafQ3 3))) (.leaf ⟨11,7⟩ ⟨176,16⟩ ⟨0,0⟩ 4)) .skip))
private theorem c_125 : checkTwoVarTree false (950272) (491520) (32768) (32768) (933888) (-344064) (16384) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_126 : checkTwoVarTree false (950272) (491520) (32768) (32768) (966656) (-344064) (16384) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX3 t_125 t_126
private theorem c_127 : checkTwoVarTree false (950272) (491520) (32768) (32768) (950272) (-344064) (32768) (16384) t_127 = true := combine_splitX3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .skip
private theorem c_128 : checkTwoVarTree false (1015808) (491520) (32768) (32768) (950272) (-344064) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitX2 t_127 t_128
private theorem c_129 : checkTwoVarTree false (983040) (491520) (65536) (32768) (950272) (-344064) (32768) (16384) t_129 = true := combine_splitX2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitY2 t_124 t_129
private theorem c_130 : checkTwoVarTree false (983040) (458752) (65536) (65536) (950272) (-344064) (32768) (16384) t_130 = true := combine_splitY2 (by decide) c_124 c_129
private def t_131 : TwoVarTree := .splitY3 t_123 t_130
private theorem c_131 : checkTwoVarTree false (983040) (458752) (65536) (65536) (950272) (-360448) (32768) (32768) t_131 = true := combine_splitY3 (by decide) c_123 c_130
private def t_132 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨176,0⟩ 5) (.leaf ⟨14,-5⟩ ⟨0,0⟩ ⟨176,0⟩ 5))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) .skip))) .skip) .skip))
private theorem c_132 : checkTwoVarTree false (983040) (458752) (65536) (65536) (1015808) (-376832) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 (.splitX2 (.leaf ⟨56,0⟩ ⟨0,0⟩ ⟨121,41⟩ 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 7) (.splitX3 (.leafQ3 2) .skip)))) .skip) .skip)
private theorem c_133 : checkTwoVarTree false (983040) (425984) (65536) (32768) (1015808) (-344064) (32768) (16384) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) .skip)) (.splitY2 (.splitX2 (.leafQ3 5) .skip) (.splitX2 (.leafQ3 5) .skip))) .skip) .skip)
private theorem c_134 : checkTwoVarTree false (983040) (491520) (65536) (32768) (1015808) (-344064) (32768) (16384) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitY2 t_133 t_134
private theorem c_135 : checkTwoVarTree false (983040) (458752) (65536) (65536) (1015808) (-344064) (32768) (16384) t_135 = true := combine_splitY2 (by decide) c_133 c_134
private def t_136 : TwoVarTree := .splitY3 t_132 t_135
private theorem c_136 : checkTwoVarTree false (983040) (458752) (65536) (65536) (1015808) (-360448) (32768) (32768) t_136 = true := combine_splitY3 (by decide) c_132 c_135
private def t_137 : TwoVarTree := .splitX3 t_131 t_136
private theorem c_137 : checkTwoVarTree false (983040) (458752) (65536) (65536) (983040) (-360448) (65536) (32768) t_137 = true := combine_splitX3 (by decide) c_131 c_136
private def t_138 : TwoVarTree := .splitX2 t_120 t_137
private theorem c_138 : checkTwoVarTree false (917504) (458752) (131072) (65536) (983040) (-360448) (65536) (32768) t_138 = true := combine_splitX2 (by decide) c_120 c_137
private def t_139 : TwoVarTree := .splitY2 t_119 t_138
private theorem c_139 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-360448) (65536) (32768) t_139 = true := combine_splitY2 (by decide) c_119 c_138
private def t_140 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨7,3⟩ 4) (.leaf ⟨200,20⟩ ⟨0,0⟩ ⟨3,2⟩ 2)) .skip)
private theorem c_140 : checkTwoVarTree false (851968) (327680) (65536) (65536) (983040) (-294912) (65536) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := (.splitX2 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨7,3⟩ 2) (.splitX3 (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨61,-19⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)))))
private theorem c_141 : checkTwoVarTree false (983040) (294912) (65536) (32768) (950272) (-311296) (32768) (16384) t_141 = true := by decide +kernel
private def t_142 : TwoVarTree := (.leaf ⟨184,-4⟩ ⟨10,-5⟩ ⟨0,0⟩ 3)
private theorem c_142 : checkTwoVarTree false (950272) (360448) (32768) (32768) (950272) (-311296) (32768) (16384) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := (.splitY2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨6,3⟩ ⟨192,4⟩ ⟨0,0⟩ 2))
private theorem c_143 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (933888) (-311296) (16384) (16384) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_144 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (966656) (-311296) (16384) (16384) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitX3 t_143 t_144
private theorem c_145 : checkTwoVarTree false (1015808) (360448) (32768) (32768) (950272) (-311296) (32768) (16384) t_145 = true := combine_splitX3 (by decide) c_143 c_144
private def t_146 : TwoVarTree := .splitX2 t_142 t_145
private theorem c_146 : checkTwoVarTree false (983040) (360448) (65536) (32768) (950272) (-311296) (32768) (16384) t_146 = true := combine_splitX2 (by decide) c_142 c_145
private def t_147 : TwoVarTree := .splitY2 t_141 t_146
private theorem c_147 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-311296) (32768) (16384) t_147 = true := combine_splitY2 (by decide) c_141 c_146
private def t_148 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨121,-42⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_148 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-278528) (32768) (16384) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitY3 t_147 t_148
private theorem c_149 : checkTwoVarTree false (983040) (327680) (65536) (65536) (950272) (-294912) (32768) (32768) t_149 = true := combine_splitY3 (by decide) c_147 c_148
private def t_150 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,5⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip)) .skip) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,5⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip) .skip)) .skip) .skip))) .skip)
private theorem c_150 : checkTwoVarTree false (983040) (327680) (65536) (65536) (1015808) (-294912) (32768) (32768) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitX3 t_149 t_150
private theorem c_151 : checkTwoVarTree false (983040) (327680) (65536) (65536) (983040) (-294912) (65536) (32768) t_151 = true := combine_splitX3 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .splitX2 t_140 t_151
private theorem c_152 : checkTwoVarTree false (917504) (327680) (131072) (65536) (983040) (-294912) (65536) (32768) t_152 = true := combine_splitX2 (by decide) c_140 c_151
private def t_153 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨7,3⟩ 3) (.leaf ⟨200,20⟩ ⟨0,0⟩ ⟨3,2⟩ 2)) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) .skip))
private theorem c_153 : checkTwoVarTree false (851968) (458752) (65536) (65536) (983040) (-294912) (65536) (32768) t_153 = true := by decide +kernel
private def t_154 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_154 : checkTwoVarTree false (983040) (425984) (65536) (32768) (950272) (-294912) (32768) (32768) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.splitX3 (.leaf ⟨11,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leafQ3 3)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leafQ3 4)) .skip))))
private theorem c_155 : checkTwoVarTree false (950272) (491520) (32768) (32768) (950272) (-311296) (32768) (16384) t_155 = true := by decide +kernel
private def t_156 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨114,-57⟩ ⟨0,0⟩ 2) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip)) .skip))
private theorem c_156 : checkTwoVarTree false (950272) (491520) (32768) (32768) (950272) (-278528) (32768) (16384) t_156 = true := by decide +kernel
private def t_157 : TwoVarTree := .splitY3 t_155 t_156
private theorem c_157 : checkTwoVarTree false (950272) (491520) (32768) (32768) (950272) (-294912) (32768) (32768) t_157 = true := combine_splitY3 (by decide) c_155 c_156
private def t_158 : TwoVarTree := .skip
private theorem c_158 : checkTwoVarTree false (1015808) (491520) (32768) (32768) (950272) (-294912) (32768) (32768) t_158 = true := by decide +kernel
private def t_159 : TwoVarTree := .splitX2 t_157 t_158
private theorem c_159 : checkTwoVarTree false (983040) (491520) (65536) (32768) (950272) (-294912) (32768) (32768) t_159 = true := combine_splitX2 (by decide) c_157 c_158
private def t_160 : TwoVarTree := .splitY2 t_154 t_159
private theorem c_160 : checkTwoVarTree false (983040) (458752) (65536) (65536) (950272) (-294912) (32768) (32768) t_160 = true := combine_splitY2 (by decide) c_154 c_159
private def t_161 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,5⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)) .skip) .skip) .skip)) .skip)
private theorem c_161 : checkTwoVarTree false (983040) (458752) (65536) (65536) (1015808) (-294912) (32768) (32768) t_161 = true := by decide +kernel
private def t_162 : TwoVarTree := .splitX3 t_160 t_161
private theorem c_162 : checkTwoVarTree false (983040) (458752) (65536) (65536) (983040) (-294912) (65536) (32768) t_162 = true := combine_splitX3 (by decide) c_160 c_161
private def t_163 : TwoVarTree := .splitX2 t_153 t_162
private theorem c_163 : checkTwoVarTree false (917504) (458752) (131072) (65536) (983040) (-294912) (65536) (32768) t_163 = true := combine_splitX2 (by decide) c_153 c_162
private def t_164 : TwoVarTree := .splitY2 t_152 t_163
private theorem c_164 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-294912) (65536) (32768) t_164 = true := combine_splitY2 (by decide) c_152 c_163
private def t_165 : TwoVarTree := .splitY3 t_139 t_164
private theorem c_165 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-327680) (65536) (65536) t_165 = true := combine_splitY3 (by decide) c_139 c_164
private def t_166 : TwoVarTree := .splitX3 t_90 t_165
private theorem c_166 : checkTwoVarTree false (917504) (393216) (131072) (131072) (917504) (-327680) (131072) (65536) t_166 = true := combine_splitX3 (by decide) c_90 c_165
private def t_167 : TwoVarTree := .splitX2 t_87 t_166
private theorem c_167 : checkTwoVarTree false (786432) (393216) (262144) (131072) (917504) (-327680) (131072) (65536) t_167 = true := combine_splitX2 (by decide) c_87 c_166
private def t_168 : TwoVarTree := .splitY2 t_86 t_167
private theorem c_168 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-327680) (131072) (65536) t_168 = true := combine_splitY2 (by decide) c_86 c_167
private def t_169 : TwoVarTree := .splitY3 t_81 t_168
private theorem c_169 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-393216) (131072) (131072) t_169 = true := combine_splitY3 (by decide) c_81 c_168
private def t_170 : TwoVarTree := .splitX3 t_8 t_169
private theorem c_170 : checkTwoVarTree false (786432) (262144) (262144) (262144) (786432) (-393216) (262144) (131072) t_170 = true := combine_splitX3 (by decide) c_8 c_169
private def t_171 : TwoVarTree := .skip
private theorem c_171 : checkTwoVarTree false (786432) (262144) (262144) (262144) (655360) (-131072) (131072) (131072) t_171 = true := by decide +kernel
private def t_172 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨212,8⟩ ⟨0,0⟩ ⟨1,1⟩ 2) .skip) (.splitX2 (.leaf ⟨212,-8⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 (.splitX3 (.leaf ⟨200,28⟩ ⟨0,0⟩ ⟨3,2⟩ 3) .skip) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) .skip))) .skip)))
private theorem c_172 : checkTwoVarTree false (786432) (131072) (262144) (131072) (917504) (-196608) (131072) (65536) t_172 = true := by decide +kernel
private def t_173 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨212,8⟩ ⟨0,0⟩ ⟨1,1⟩ 3) (.leaf ⟨212,8⟩ ⟨0,0⟩ ⟨1,1⟩ 3)) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨200,28⟩ ⟨0,0⟩ ⟨3,2⟩ 2) .skip))) .skip))
private theorem c_173 : checkTwoVarTree false (655360) (393216) (131072) (131072) (917504) (-196608) (131072) (65536) t_173 = true := by decide +kernel
private def t_174 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨148,-10⟩ ⟨1,-1⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨204,-4⟩ ⟨8,-5⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨114,-59⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_174 : checkTwoVarTree false (917504) (393216) (131072) (131072) (851968) (-196608) (65536) (65536) t_174 = true := by decide +kernel
private def t_175 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨200,28⟩ ⟨0,0⟩ ⟨3,2⟩ 3) .skip) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))) .skip))
private theorem c_175 : checkTwoVarTree false (917504) (327680) (131072) (65536) (983040) (-229376) (65536) (32768) t_175 = true := by decide +kernel
private def t_176 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨200,28⟩ ⟨0,0⟩ ⟨3,2⟩ 3) .skip) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip)) .skip)) .skip))
private theorem c_176 : checkTwoVarTree false (917504) (458752) (131072) (65536) (983040) (-229376) (65536) (32768) t_176 = true := by decide +kernel
private def t_177 : TwoVarTree := .splitY2 t_175 t_176
private theorem c_177 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-229376) (65536) (32768) t_177 = true := combine_splitY2 (by decide) c_175 c_176
private def t_178 : TwoVarTree := .skip
private theorem c_178 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-163840) (65536) (32768) t_178 = true := by decide +kernel
private def t_179 : TwoVarTree := .splitY3 t_177 t_178
private theorem c_179 : checkTwoVarTree false (917504) (393216) (131072) (131072) (983040) (-196608) (65536) (65536) t_179 = true := combine_splitY3 (by decide) c_177 c_178
private def t_180 : TwoVarTree := .splitX3 t_174 t_179
private theorem c_180 : checkTwoVarTree false (917504) (393216) (131072) (131072) (917504) (-196608) (131072) (65536) t_180 = true := combine_splitX3 (by decide) c_174 c_179
private def t_181 : TwoVarTree := .splitX2 t_173 t_180
private theorem c_181 : checkTwoVarTree false (786432) (393216) (262144) (131072) (917504) (-196608) (131072) (65536) t_181 = true := combine_splitX2 (by decide) c_173 c_180
private def t_182 : TwoVarTree := .splitY2 t_172 t_181
private theorem c_182 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-196608) (131072) (65536) t_182 = true := combine_splitY2 (by decide) c_172 c_181
private def t_183 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 1))) .skip))
private theorem c_183 : checkTwoVarTree false (786432) (131072) (262144) (131072) (917504) (-65536) (131072) (65536) t_183 = true := by decide +kernel
private def t_184 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨204,40⟩ ⟨0,0⟩ ⟨1,1⟩ 2) (.leaf ⟨204,40⟩ ⟨0,0⟩ ⟨1,1⟩ 2)) .skip) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨128,0⟩ ⟨114,-59⟩ ⟨0,0⟩ 1) .skip)))) .skip))
private theorem c_184 : checkTwoVarTree false (786432) (393216) (262144) (131072) (917504) (-65536) (131072) (65536) t_184 = true := by decide +kernel
private def t_185 : TwoVarTree := .splitY2 t_183 t_184
private theorem c_185 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-65536) (131072) (65536) t_185 = true := combine_splitY2 (by decide) c_183 c_184
private def t_186 : TwoVarTree := .splitY3 t_182 t_185
private theorem c_186 : checkTwoVarTree false (786432) (262144) (262144) (262144) (917504) (-131072) (131072) (131072) t_186 = true := combine_splitY3 (by decide) c_182 c_185
private def t_187 : TwoVarTree := .splitX3 t_171 t_186
private theorem c_187 : checkTwoVarTree false (786432) (262144) (262144) (262144) (786432) (-131072) (262144) (131072) t_187 = true := combine_splitX3 (by decide) c_171 c_186
private def t_188 : TwoVarTree := .splitY3 t_170 t_187
private theorem c_188 : checkTwoVarTree false (786432) (262144) (262144) (262144) (786432) (-262144) (262144) (262144) t_188 = true := combine_splitY3 (by decide) c_170 c_187
private def t_189 : TwoVarTree := .splitX2 t_1 t_188
private theorem c_189 : checkTwoVarTree false (524288) (262144) (524288) (262144) (786432) (-262144) (262144) (262144) t_189 = true := combine_splitX2 (by decide) c_1 c_188
private def t_190 : TwoVarTree := .splitX3 t_0 t_189
private theorem c_190 : checkTwoVarTree false (524288) (262144) (524288) (262144) (524288) (-262144) (524288) (262144) t_190 = true := combine_splitX3 (by decide) c_0 c_189

def s2_tree_77 : TwoVarTree := t_190
theorem s2_cert_77 : checkTwoVarTree false (524288) (262144) (524288) (262144) (524288) (-262144) (524288) (262144) s2_tree_77 = true := c_190

end DualSmale
