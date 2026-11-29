import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (655360) (131072) (131072) (131072) (917504) (458752) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨5,-3⟩ 2) (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,-3⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,-3⟩ 2) .skip)))))
private theorem c_1 : checkTwoVarTree true (917504) (131072) (131072) (131072) (851968) (425984) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨204,0⟩ ⟨0,0⟩ ⟨3,-2⟩ 2) .skip) (.splitX3 (.leaf ⟨192,-16⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨8,-5⟩ 4) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3)) .skip))))))
private theorem c_2 : checkTwoVarTree true (917504) (131072) (131072) (131072) (851968) (491520) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (917504) (131072) (131072) (131072) (851968) (458752) (65536) (65536) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) .skip) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 5) .skip) .skip))) .skip))) (.splitY2 (.splitX2 .skip .skip) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip .skip)) (.splitY2 .skip (.splitX2 .skip .skip))) .skip))))
private theorem c_4 : checkTwoVarTree true (917504) (131072) (131072) (131072) (983040) (458752) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (917504) (131072) (131072) (131072) (917504) (458752) (131072) (65536) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (786432) (131072) (262144) (131072) (917504) (458752) (131072) (65536) t_6 = true := combine_splitX2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,-3⟩ 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)))) .skip)
private theorem c_7 : checkTwoVarTree true (655360) (393216) (131072) (131072) (917504) (458752) (131072) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨5,-3⟩ 2) (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,-3⟩ 3))) (.splitX3 (.leaf ⟨204,0⟩ ⟨0,0⟩ ⟨3,-2⟩ 2) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨8,-5⟩ 2)) (.splitX2 .skip (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨8,-5⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))))))
private theorem c_8 : checkTwoVarTree true (851968) (327680) (65536) (65536) (851968) (458752) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨200,-8⟩ ⟨7,-3⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.leaf ⟨184,-4⟩ ⟨10,-5⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)))))
private theorem c_9 : checkTwoVarTree true (983040) (327680) (65536) (65536) (851968) (425984) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.leaf ⟨32,0⟩ ⟨3,-1⟩ ⟨0,0⟩ 6)
private theorem c_10 : checkTwoVarTree true (983040) (327680) (65536) (65536) (819200) (491520) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨8,-5⟩ 8) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨12,-7⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨121,-42⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip))))
private theorem c_11 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (475136) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 4)) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)))))
private theorem c_12 : checkTwoVarTree true (983040) (294912) (65536) (32768) (884736) (507904) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-7⟩ 4) (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 4)))
private theorem c_13 : checkTwoVarTree true (950272) (360448) (32768) (32768) (884736) (507904) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)
private theorem c_14 : checkTwoVarTree true (1015808) (344064) (32768) (16384) (868352) (507904) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_15 : checkTwoVarTree true (1015808) (344064) (32768) (16384) (901120) (499712) (16384) (8192) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 4)))) .skip)
private theorem c_16 : checkTwoVarTree true (1015808) (344064) (32768) (16384) (901120) (516096) (16384) (8192) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (1015808) (344064) (32768) (16384) (901120) (507904) (16384) (16384) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX3 t_14 t_17
private theorem c_18 : checkTwoVarTree true (1015808) (344064) (32768) (16384) (884736) (507904) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_19 : checkTwoVarTree true (1015808) (376832) (32768) (16384) (884736) (507904) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (884736) (507904) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitX2 t_13 t_20
private theorem c_21 : checkTwoVarTree true (983040) (360448) (65536) (32768) (884736) (507904) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_13 c_20
private def t_22 : TwoVarTree := .splitY2 t_12 t_21
private theorem c_22 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (507904) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_12 c_21
private def t_23 : TwoVarTree := .splitY3 t_11 t_22
private theorem c_23 : checkTwoVarTree true (983040) (327680) (65536) (65536) (884736) (491520) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_11 c_22
private def t_24 : TwoVarTree := .splitX3 t_10 t_23
private theorem c_24 : checkTwoVarTree true (983040) (327680) (65536) (65536) (851968) (491520) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_10 c_23
private def t_25 : TwoVarTree := .splitY3 t_9 t_24
private theorem c_25 : checkTwoVarTree true (983040) (327680) (65536) (65536) (851968) (458752) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_9 c_24
private def t_26 : TwoVarTree := .splitX2 t_8 t_25
private theorem c_26 : checkTwoVarTree true (917504) (327680) (131072) (65536) (851968) (458752) (65536) (65536) t_26 = true := combine_splitX2 (by decide) c_8 c_25
private def t_27 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨144,0⟩ ⟨0,0⟩ ⟨5,-3⟩ 3) (.splitY2 (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,-3⟩ 3) (.leaf ⟨200,4⟩ ⟨0,0⟩ ⟨6,-3⟩ 3))))
private theorem c_27 : checkTwoVarTree true (851968) (458752) (65536) (65536) (851968) (425984) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.leaf ⟨204,-4⟩ ⟨8,-5⟩ ⟨0,0⟩ 3)
private theorem c_28 : checkTwoVarTree true (851968) (458752) (65536) (65536) (819200) (491520) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨8,-5⟩ 3)) (.splitX2 (.leaf ⟨200,-4⟩ ⟨0,0⟩ ⟨8,-5⟩ 2) (.leaf ⟨192,0⟩ ⟨11,-7⟩ ⟨0,0⟩ 4)))
private theorem c_29 : checkTwoVarTree true (851968) (458752) (65536) (65536) (884736) (475136) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3))) (.splitX2 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨13,-8⟩ 3))))
private theorem c_30 : checkTwoVarTree true (851968) (458752) (65536) (65536) (884736) (507904) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (851968) (458752) (65536) (65536) (884736) (491520) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (851968) (458752) (65536) (65536) (851968) (491520) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := .splitY3 t_27 t_32
private theorem c_33 : checkTwoVarTree true (851968) (458752) (65536) (65536) (851968) (458752) (65536) (65536) t_33 = true := combine_splitY3 (by decide) c_27 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 4) (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 6)))))) .skip)
private theorem c_34 : checkTwoVarTree true (983040) (425984) (65536) (32768) (851968) (458752) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨14,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.leaf ⟨128,0⟩ ⟨114,-57⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY3 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))))
private theorem c_35 : checkTwoVarTree true (950272) (475136) (32768) (16384) (851968) (458752) (65536) (65536) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨128,0⟩ ⟨112,-61⟩ ⟨0,0⟩ 2) .skip))
private theorem c_36 : checkTwoVarTree true (950272) (507904) (32768) (16384) (851968) (425984) (65536) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2)
private theorem c_37 : checkTwoVarTree true (950272) (507904) (32768) (16384) (819200) (491520) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨14,7⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) .skip) .skip)
private theorem c_38 : checkTwoVarTree true (950272) (507904) (32768) (16384) (884736) (475136) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨14,7⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip))) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨14,7⟩ ⟨144,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.leafQ3 3) .skip))) .skip)))
private theorem c_39 : checkTwoVarTree true (950272) (507904) (32768) (16384) (884736) (507904) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (950272) (507904) (32768) (16384) (884736) (491520) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (950272) (507904) (32768) (16384) (851968) (491520) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := .splitY3 t_36 t_41
private theorem c_42 : checkTwoVarTree true (950272) (507904) (32768) (16384) (851968) (458752) (65536) (65536) t_42 = true := combine_splitY3 (by decide) c_36 c_41
private def t_43 : TwoVarTree := .splitY2 t_35 t_42
private theorem c_43 : checkTwoVarTree true (950272) (491520) (32768) (32768) (851968) (458752) (65536) (65536) t_43 = true := combine_splitY2 (by decide) c_35 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (851968) (458752) (65536) (65536) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (983040) (491520) (65536) (32768) (851968) (458752) (65536) (65536) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_34 t_45
private theorem c_46 : checkTwoVarTree true (983040) (458752) (65536) (65536) (851968) (458752) (65536) (65536) t_46 = true := combine_splitY2 (by decide) c_34 c_45
private def t_47 : TwoVarTree := .splitX2 t_33 t_46
private theorem c_47 : checkTwoVarTree true (917504) (458752) (131072) (65536) (851968) (458752) (65536) (65536) t_47 = true := combine_splitX2 (by decide) c_33 c_46
private def t_48 : TwoVarTree := .splitY2 t_26 t_47
private theorem c_48 : checkTwoVarTree true (917504) (393216) (131072) (131072) (851968) (458752) (65536) (65536) t_48 = true := combine_splitY2 (by decide) c_26 c_47
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))) .skip) .skip)
private theorem c_49 : checkTwoVarTree true (851968) (327680) (65536) (65536) (983040) (425984) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) (.splitY3 (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3)) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip))))) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) .skip)) (.leaf ⟨0,0⟩ ⟨15,1⟩ ⟨128,0⟩ 5))) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 3) .skip) .skip)))))
private theorem c_50 : checkTwoVarTree true (983040) (294912) (65536) (32768) (950272) (409600) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)))))
private theorem c_51 : checkTwoVarTree true (950272) (360448) (32768) (32768) (950272) (409600) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨121,-41⟩ ⟨0,0⟩ 3) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 8)) .skip) (.splitX2 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_52 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (933888) (409600) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leafQ3 3)) .skip)))
private theorem c_53 : checkTwoVarTree true (999424) (344064) (16384) (16384) (958464) (401408) (8192) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨15,1⟩ ⟨128,0⟩ 4) .skip)) (.splitY2 (.leaf ⟨0,0⟩ ⟨15,1⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 4) .skip)))
private theorem c_54 : checkTwoVarTree true (999424) (344064) (16384) (16384) (974848) (401408) (8192) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (999424) (344064) (16384) (16384) (966656) (401408) (16384) (8192) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (1032192) (344064) (16384) (16384) (966656) (401408) (16384) (8192) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (1015808) (344064) (32768) (16384) (966656) (401408) (16384) (8192) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 6) (.splitY2 (.leaf ⟨14,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-1⟩ 4) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-1⟩ 4) .skip))) .skip)
private theorem c_58 : checkTwoVarTree true (1015808) (376832) (32768) (16384) (966656) (401408) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (966656) (401408) (16384) (8192) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨14,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.leaf ⟨14,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip)) .skip) .skip))
private theorem c_60 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (966656) (417792) (16384) (8192) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (966656) (409600) (16384) (16384) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX3 t_52 t_61
private theorem c_62 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (950272) (409600) (32768) (16384) t_62 = true := combine_splitX3 (by decide) c_52 c_61
private def t_63 : TwoVarTree := .splitX2 t_51 t_62
private theorem c_63 : checkTwoVarTree true (983040) (360448) (65536) (32768) (950272) (409600) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_51 c_62
private def t_64 : TwoVarTree := .splitY2 t_50 t_63
private theorem c_64 : checkTwoVarTree true (983040) (327680) (65536) (65536) (950272) (409600) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_50 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 4)) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 3) .skip))) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨15,2⟩ ⟨128,0⟩ 4))) .skip) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨15,2⟩ ⟨128,0⟩ 4) .skip) .skip)))))
private theorem c_65 : checkTwoVarTree true (983040) (294912) (65536) (32768) (950272) (442368) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3)) (.splitY2 (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 4))) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨117,-53⟩ 5) .skip)) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨117,-52⟩ 3) (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨80,0⟩ 5)) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨7,1⟩ ⟨176,0⟩ 3) .skip)))))
private theorem c_66 : checkTwoVarTree true (950272) (360448) (32768) (32768) (950272) (442368) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)))) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 4))) .skip))
private theorem c_67 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (933888) (434176) (16384) (8192) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨15,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitX2 (.leafQ3 6) .skip) (.splitX2 (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)))) .skip)
private theorem c_68 : checkTwoVarTree true (1015808) (344064) (32768) (16384) (933888) (450560) (16384) (8192) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) .skip)
private theorem c_69 : checkTwoVarTree true (1015808) (376832) (32768) (16384) (933888) (450560) (16384) (8192) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (933888) (450560) (16384) (8192) t_70 = true := combine_splitY2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (933888) (442368) (16384) (16384) t_71 = true := combine_splitY3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) .skip))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨7,-1⟩ 4) .skip) (.splitY2 (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨7,-1⟩ 3) .skip)) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨15,2⟩ ⟨128,0⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,-1⟩ 3) .skip) .skip) .skip) .skip)))
private theorem c_72 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (966656) (442368) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (950272) (442368) (32768) (16384) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_66 t_73
private theorem c_74 : checkTwoVarTree true (983040) (360448) (65536) (32768) (950272) (442368) (32768) (16384) t_74 = true := combine_splitX2 (by decide) c_66 c_73
private def t_75 : TwoVarTree := .splitY2 t_65 t_74
private theorem c_75 : checkTwoVarTree true (983040) (327680) (65536) (65536) (950272) (442368) (32768) (16384) t_75 = true := combine_splitY2 (by decide) c_65 c_74
private def t_76 : TwoVarTree := .splitY3 t_64 t_75
private theorem c_76 : checkTwoVarTree true (983040) (327680) (65536) (65536) (950272) (425984) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_64 c_75
private def t_77 : TwoVarTree := .skip
private theorem c_77 : checkTwoVarTree true (983040) (327680) (65536) (65536) (1015808) (425984) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (983040) (327680) (65536) (65536) (983040) (425984) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_49 t_78
private theorem c_79 : checkTwoVarTree true (917504) (327680) (131072) (65536) (983040) (425984) (65536) (32768) t_79 = true := combine_splitX2 (by decide) c_49 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip)) (.splitX2 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 4) (.splitX3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 2) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 3) (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨117,-51⟩ 5)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))))))
private theorem c_80 : checkTwoVarTree true (851968) (458752) (65536) (65536) (950272) (409600) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 3) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 4) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨64,0⟩ 4) .skip))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨3,-1⟩ ⟨176,0⟩ 4)))))))
private theorem c_81 : checkTwoVarTree true (851968) (458752) (65536) (65536) (950272) (442368) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (851968) (458752) (65536) (65536) (950272) (425984) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .skip
private theorem c_83 : checkTwoVarTree true (851968) (458752) (65536) (65536) (1015808) (425984) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (851968) (458752) (65536) (65536) (983040) (425984) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.leaf ⟨80,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 4)
private theorem c_85 : checkTwoVarTree true (950272) (425984) (32768) (32768) (933888) (409600) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨15,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leafQ3 3) .skip)) (.leaf ⟨0,0⟩ ⟨3,0⟩ ⟨128,0⟩ 4))))
private theorem c_86 : checkTwoVarTree true (950272) (409600) (32768) (16384) (966656) (401408) (16384) (8192) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨7,-3⟩ 2)
private theorem c_87 : checkTwoVarTree true (933888) (442368) (16384) (16384) (966656) (401408) (16384) (8192) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨0,0⟩ ⟨160,8⟩ ⟨7,1⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨0,0⟩ ⟨144,8⟩ ⟨7,1⟩ 3))))
private theorem c_88 : checkTwoVarTree true (966656) (442368) (16384) (16384) (966656) (401408) (16384) (8192) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (950272) (442368) (32768) (16384) (966656) (401408) (16384) (8192) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitY2 t_86 t_89
private theorem c_90 : checkTwoVarTree true (950272) (425984) (32768) (32768) (966656) (401408) (16384) (8192) t_90 = true := combine_splitY2 (by decide) c_86 c_89
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leafQ3 5) .skip)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leafQ3 3) .skip))) .skip))
private theorem c_91 : checkTwoVarTree true (950272) (409600) (32768) (16384) (966656) (417792) (16384) (8192) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_92 : checkTwoVarTree true (950272) (442368) (32768) (16384) (966656) (417792) (16384) (8192) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (950272) (425984) (32768) (32768) (966656) (417792) (16384) (8192) t_93 = true := combine_splitY2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY3 t_90 t_93
private theorem c_94 : checkTwoVarTree true (950272) (425984) (32768) (32768) (966656) (409600) (16384) (16384) t_94 = true := combine_splitY3 (by decide) c_90 c_93
private def t_95 : TwoVarTree := .splitX3 t_85 t_94
private theorem c_95 : checkTwoVarTree true (950272) (425984) (32768) (32768) (950272) (409600) (32768) (16384) t_95 = true := combine_splitX3 (by decide) c_85 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (950272) (409600) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (983040) (425984) (65536) (32768) (950272) (409600) (32768) (16384) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 6))) .skip)))
private theorem c_98 : checkTwoVarTree true (950272) (491520) (32768) (32768) (933888) (409600) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨14,-7⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.leafQ3 4) .skip))) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip)) .skip) .skip)))
private theorem c_99 : checkTwoVarTree true (950272) (491520) (32768) (32768) (966656) (409600) (16384) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (950272) (491520) (32768) (32768) (950272) (409600) (32768) (16384) t_100 = true := combine_splitX3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .skip
private theorem c_101 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (950272) (409600) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (983040) (491520) (65536) (32768) (950272) (409600) (32768) (16384) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY2 t_97 t_102
private theorem c_103 : checkTwoVarTree true (983040) (458752) (65536) (65536) (950272) (409600) (32768) (16384) t_103 = true := combine_splitY2 (by decide) c_97 c_102
private def t_104 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨112,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨160,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 6) (.leaf ⟨64,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 4)))
private theorem c_104 : checkTwoVarTree true (950272) (425984) (32768) (32768) (933888) (442368) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨117,-53⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 3) .skip)) (.leaf ⟨0,0⟩ ⟨15,0⟩ ⟨128,0⟩ 4)) .skip))
private theorem c_105 : checkTwoVarTree true (950272) (409600) (32768) (16384) (966656) (434176) (16384) (8192) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨117,-53⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨1,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨1,0⟩ 3))) .skip))
private theorem c_106 : checkTwoVarTree true (950272) (442368) (32768) (16384) (966656) (434176) (16384) (8192) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (950272) (425984) (32768) (32768) (966656) (434176) (16384) (8192) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨0,0⟩ ⟨7,1⟩ ⟨128,8⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨176,0⟩ 2) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) .skip) .skip)))
private theorem c_108 : checkTwoVarTree true (950272) (425984) (32768) (32768) (966656) (450560) (16384) (8192) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (950272) (425984) (32768) (32768) (966656) (442368) (16384) (16384) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitX3 t_104 t_109
private theorem c_110 : checkTwoVarTree true (950272) (425984) (32768) (32768) (950272) (442368) (32768) (16384) t_110 = true := combine_splitX3 (by decide) c_104 c_109
private def t_111 : TwoVarTree := .skip
private theorem c_111 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (950272) (442368) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (983040) (425984) (65536) (32768) (950272) (442368) (32768) (16384) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 (.leaf ⟨14,7⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip))) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.splitX3 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip))) .skip)))
private theorem c_113 : checkTwoVarTree true (950272) (491520) (32768) (32768) (933888) (442368) (16384) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 5)) (.leaf ⟨7,3⟩ ⟨0,0⟩ ⟨80,0⟩ 3)) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip) (.splitY2 (.leafQ3 4) .skip)) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,0⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) .skip) .skip) .skip)))
private theorem c_114 : checkTwoVarTree true (950272) (491520) (32768) (32768) (966656) (442368) (16384) (16384) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitX3 t_113 t_114
private theorem c_115 : checkTwoVarTree true (950272) (491520) (32768) (32768) (950272) (442368) (32768) (16384) t_115 = true := combine_splitX3 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .skip
private theorem c_116 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (950272) (442368) (32768) (16384) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (983040) (491520) (65536) (32768) (950272) (442368) (32768) (16384) t_117 = true := combine_splitX2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY2 t_112 t_117
private theorem c_118 : checkTwoVarTree true (983040) (458752) (65536) (65536) (950272) (442368) (32768) (16384) t_118 = true := combine_splitY2 (by decide) c_112 c_117
private def t_119 : TwoVarTree := .splitY3 t_103 t_118
private theorem c_119 : checkTwoVarTree true (983040) (458752) (65536) (65536) (950272) (425984) (32768) (32768) t_119 = true := combine_splitY3 (by decide) c_103 c_118
private def t_120 : TwoVarTree := .skip
private theorem c_120 : checkTwoVarTree true (983040) (458752) (65536) (65536) (1015808) (425984) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX3 t_119 t_120
private theorem c_121 : checkTwoVarTree true (983040) (458752) (65536) (65536) (983040) (425984) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitX2 t_84 t_121
private theorem c_122 : checkTwoVarTree true (917504) (458752) (131072) (65536) (983040) (425984) (65536) (32768) t_122 = true := combine_splitX2 (by decide) c_84 c_121
private def t_123 : TwoVarTree := .splitY2 t_79 t_122
private theorem c_123 : checkTwoVarTree true (917504) (393216) (131072) (131072) (983040) (425984) (65536) (32768) t_123 = true := combine_splitY2 (by decide) c_79 c_122
private def t_124 : TwoVarTree := .skip
private theorem c_124 : checkTwoVarTree true (851968) (327680) (65536) (65536) (983040) (491520) (65536) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 4) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)))) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-5⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨15,3⟩ ⟨160,0⟩ 4)) .skip))) .skip))
private theorem c_125 : checkTwoVarTree true (983040) (294912) (65536) (32768) (950272) (475136) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 4)) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨7,2⟩ ⟨176,24⟩ 3))))) .skip)
private theorem c_126 : checkTwoVarTree true (950272) (360448) (32768) (32768) (950272) (475136) (32768) (16384) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨14,5⟩ ⟨144,0⟩ ⟨0,0⟩ 6))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 4) .skip)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) .skip)))) .skip)
private theorem c_127 : checkTwoVarTree true (1015808) (344064) (32768) (16384) (933888) (466944) (16384) (8192) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-2⟩ 4))) .skip)
private theorem c_128 : checkTwoVarTree true (1015808) (376832) (32768) (16384) (933888) (466944) (16384) (8192) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (933888) (466944) (16384) (8192) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨14,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 4) .skip))) (.leaf ⟨0,0⟩ ⟨15,2⟩ ⟨128,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨12,5⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨144,-4⟩ ⟨11,-2⟩ 5) .skip)) .skip))
private theorem c_130 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (933888) (483328) (16384) (8192) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitY3 t_129 t_130
private theorem c_131 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (933888) (475136) (16384) (16384) t_131 = true := combine_splitY3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .skip
private theorem c_132 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (966656) (475136) (16384) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitX3 t_131 t_132
private theorem c_133 : checkTwoVarTree true (1015808) (360448) (32768) (32768) (950272) (475136) (32768) (16384) t_133 = true := combine_splitX3 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitX2 t_126 t_133
private theorem c_134 : checkTwoVarTree true (983040) (360448) (65536) (32768) (950272) (475136) (32768) (16384) t_134 = true := combine_splitX2 (by decide) c_126 c_133
private def t_135 : TwoVarTree := .splitY2 t_125 t_134
private theorem c_135 : checkTwoVarTree true (983040) (327680) (65536) (65536) (950272) (475136) (32768) (16384) t_135 = true := combine_splitY2 (by decide) c_125 c_134
private def t_136 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) (.leaf ⟨0,0⟩ ⟨15,3⟩ ⟨128,0⟩ 3)) .skip) .skip)) .skip) .skip))
private theorem c_136 : checkTwoVarTree true (983040) (294912) (65536) (32768) (950272) (507904) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨113,-61⟩ 3) .skip)) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨113,-60⟩ 3) (.leafQ3 4)) .skip))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) .skip)) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) .skip))) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨7,-2⟩ 5) .skip) .skip)) .skip) .skip))
private theorem c_137 : checkTwoVarTree true (983040) (360448) (65536) (32768) (950272) (507904) (32768) (16384) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := .splitY2 t_136 t_137
private theorem c_138 : checkTwoVarTree true (983040) (327680) (65536) (65536) (950272) (507904) (32768) (16384) t_138 = true := combine_splitY2 (by decide) c_136 c_137
private def t_139 : TwoVarTree := .splitY3 t_135 t_138
private theorem c_139 : checkTwoVarTree true (983040) (327680) (65536) (65536) (950272) (491520) (32768) (32768) t_139 = true := combine_splitY3 (by decide) c_135 c_138
private def t_140 : TwoVarTree := .skip
private theorem c_140 : checkTwoVarTree true (983040) (327680) (65536) (65536) (1015808) (491520) (32768) (32768) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitX3 t_139 t_140
private theorem c_141 : checkTwoVarTree true (983040) (327680) (65536) (65536) (983040) (491520) (65536) (32768) t_141 = true := combine_splitX3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := .splitX2 t_124 t_141
private theorem c_142 : checkTwoVarTree true (917504) (327680) (131072) (65536) (983040) (491520) (65536) (32768) t_142 = true := combine_splitX2 (by decide) c_124 c_141
private def t_143 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 3) .skip)) (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 4) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨113,-60⟩ 5) (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip))) .skip) .skip)))) .skip)
private theorem c_143 : checkTwoVarTree true (851968) (458752) (65536) (65536) (983040) (491520) (65536) (32768) t_143 = true := by decide +kernel
private def t_144 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-7⟩ 5) (.leaf ⟨64,0⟩ ⟨7,-3⟩ ⟨0,0⟩ 6))
private theorem c_144 : checkTwoVarTree true (950272) (425984) (32768) (32768) (933888) (466944) (16384) (8192) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 3) .skip)) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 3) .skip))) (.leaf ⟨0,0⟩ ⟨7,1⟩ ⟨128,8⟩ 3)))
private theorem c_145 : checkTwoVarTree true (950272) (409600) (32768) (16384) (933888) (483328) (16384) (8192) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leafQ3 6)) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 7)) .skip)))
private theorem c_146 : checkTwoVarTree true (950272) (442368) (32768) (16384) (933888) (483328) (16384) (8192) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := .splitY2 t_145 t_146
private theorem c_147 : checkTwoVarTree true (950272) (425984) (32768) (32768) (933888) (483328) (16384) (8192) t_147 = true := combine_splitY2 (by decide) c_145 c_146
private def t_148 : TwoVarTree := .splitY3 t_144 t_147
private theorem c_148 : checkTwoVarTree true (950272) (425984) (32768) (32768) (933888) (475136) (16384) (16384) t_148 = true := combine_splitY3 (by decide) c_144 c_147
private def t_149 : TwoVarTree := .skip
private theorem c_149 : checkTwoVarTree true (950272) (425984) (32768) (32768) (966656) (475136) (16384) (16384) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := .splitX3 t_148 t_149
private theorem c_150 : checkTwoVarTree true (950272) (425984) (32768) (32768) (950272) (475136) (32768) (16384) t_150 = true := combine_splitX3 (by decide) c_148 c_149
private def t_151 : TwoVarTree := .skip
private theorem c_151 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (950272) (475136) (32768) (16384) t_151 = true := by decide +kernel
private def t_152 : TwoVarTree := .splitX2 t_150 t_151
private theorem c_152 : checkTwoVarTree true (983040) (425984) (65536) (32768) (950272) (475136) (32768) (16384) t_152 = true := combine_splitX2 (by decide) c_150 c_151
private def t_153 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨14,7⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) (.splitY2 (.leaf ⟨14,7⟩ ⟨144,0⟩ ⟨0,0⟩ 4) .skip)) (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.splitY2 (.leafQ3 3) .skip))) .skip))
private theorem c_153 : checkTwoVarTree true (950272) (491520) (32768) (32768) (933888) (466944) (16384) (8192) t_153 = true := by decide +kernel
private def t_154 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,0⟩ 3)) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 2) .skip) .skip)) (.splitY3 (.leafQ3 4) .skip)) .skip))
private theorem c_154 : checkTwoVarTree true (950272) (491520) (32768) (32768) (933888) (483328) (16384) (8192) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := .splitY3 t_153 t_154
private theorem c_155 : checkTwoVarTree true (950272) (491520) (32768) (32768) (933888) (475136) (16384) (16384) t_155 = true := combine_splitY3 (by decide) c_153 c_154
private def t_156 : TwoVarTree := .skip
private theorem c_156 : checkTwoVarTree true (950272) (491520) (32768) (32768) (966656) (475136) (16384) (16384) t_156 = true := by decide +kernel
private def t_157 : TwoVarTree := .splitX3 t_155 t_156
private theorem c_157 : checkTwoVarTree true (950272) (491520) (32768) (32768) (950272) (475136) (32768) (16384) t_157 = true := combine_splitX3 (by decide) c_155 c_156
private def t_158 : TwoVarTree := .skip
private theorem c_158 : checkTwoVarTree true (1015808) (491520) (32768) (32768) (950272) (475136) (32768) (16384) t_158 = true := by decide +kernel
private def t_159 : TwoVarTree := .splitX2 t_157 t_158
private theorem c_159 : checkTwoVarTree true (983040) (491520) (65536) (32768) (950272) (475136) (32768) (16384) t_159 = true := combine_splitX2 (by decide) c_157 c_158
private def t_160 : TwoVarTree := .splitY2 t_152 t_159
private theorem c_160 : checkTwoVarTree true (983040) (458752) (65536) (65536) (950272) (475136) (32768) (16384) t_160 = true := combine_splitY2 (by decide) c_152 c_159
private def t_161 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨113,-61⟩ 2) .skip) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) .skip)) (.leaf ⟨0,0⟩ ⟨7,1⟩ ⟨128,0⟩ 3)) .skip))
private theorem c_161 : checkTwoVarTree true (950272) (409600) (32768) (16384) (933888) (499712) (16384) (8192) t_161 = true := by decide +kernel
private def t_162 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨113,-61⟩ 3) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leaf ⟨0,0⟩ ⟨176,-8⟩ ⟨7,-1⟩ 2)) (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨160,-8⟩ ⟨7,-1⟩ 2))) .skip))
private theorem c_162 : checkTwoVarTree true (950272) (442368) (32768) (16384) (933888) (499712) (16384) (8192) t_162 = true := by decide +kernel
private def t_163 : TwoVarTree := .splitY2 t_161 t_162
private theorem c_163 : checkTwoVarTree true (950272) (425984) (32768) (32768) (933888) (499712) (16384) (8192) t_163 = true := combine_splitY2 (by decide) c_161 c_162
private def t_164 : TwoVarTree := .skip
private theorem c_164 : checkTwoVarTree true (950272) (425984) (32768) (32768) (933888) (516096) (16384) (8192) t_164 = true := by decide +kernel
private def t_165 : TwoVarTree := .splitY3 t_163 t_164
private theorem c_165 : checkTwoVarTree true (950272) (425984) (32768) (32768) (933888) (507904) (16384) (16384) t_165 = true := combine_splitY3 (by decide) c_163 c_164
private def t_166 : TwoVarTree := .skip
private theorem c_166 : checkTwoVarTree true (950272) (425984) (32768) (32768) (966656) (507904) (16384) (16384) t_166 = true := by decide +kernel
private def t_167 : TwoVarTree := .splitX3 t_165 t_166
private theorem c_167 : checkTwoVarTree true (950272) (425984) (32768) (32768) (950272) (507904) (32768) (16384) t_167 = true := combine_splitX3 (by decide) c_165 c_166
private def t_168 : TwoVarTree := .skip
private theorem c_168 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (950272) (507904) (32768) (16384) t_168 = true := by decide +kernel
private def t_169 : TwoVarTree := .splitX2 t_167 t_168
private theorem c_169 : checkTwoVarTree true (983040) (425984) (65536) (32768) (950272) (507904) (32768) (16384) t_169 = true := combine_splitX2 (by decide) c_167 c_168
private def t_170 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 5)) .skip) .skip)) .skip) .skip) .skip)
private theorem c_170 : checkTwoVarTree true (983040) (491520) (65536) (32768) (950272) (507904) (32768) (16384) t_170 = true := by decide +kernel
private def t_171 : TwoVarTree := .splitY2 t_169 t_170
private theorem c_171 : checkTwoVarTree true (983040) (458752) (65536) (65536) (950272) (507904) (32768) (16384) t_171 = true := combine_splitY2 (by decide) c_169 c_170
private def t_172 : TwoVarTree := .splitY3 t_160 t_171
private theorem c_172 : checkTwoVarTree true (983040) (458752) (65536) (65536) (950272) (491520) (32768) (32768) t_172 = true := combine_splitY3 (by decide) c_160 c_171
private def t_173 : TwoVarTree := .skip
private theorem c_173 : checkTwoVarTree true (983040) (458752) (65536) (65536) (1015808) (491520) (32768) (32768) t_173 = true := by decide +kernel
private def t_174 : TwoVarTree := .splitX3 t_172 t_173
private theorem c_174 : checkTwoVarTree true (983040) (458752) (65536) (65536) (983040) (491520) (65536) (32768) t_174 = true := combine_splitX3 (by decide) c_172 c_173
private def t_175 : TwoVarTree := .splitX2 t_143 t_174
private theorem c_175 : checkTwoVarTree true (917504) (458752) (131072) (65536) (983040) (491520) (65536) (32768) t_175 = true := combine_splitX2 (by decide) c_143 c_174
private def t_176 : TwoVarTree := .splitY2 t_142 t_175
private theorem c_176 : checkTwoVarTree true (917504) (393216) (131072) (131072) (983040) (491520) (65536) (32768) t_176 = true := combine_splitY2 (by decide) c_142 c_175
private def t_177 : TwoVarTree := .splitY3 t_123 t_176
private theorem c_177 : checkTwoVarTree true (917504) (393216) (131072) (131072) (983040) (458752) (65536) (65536) t_177 = true := combine_splitY3 (by decide) c_123 c_176
private def t_178 : TwoVarTree := .splitX3 t_48 t_177
private theorem c_178 : checkTwoVarTree true (917504) (393216) (131072) (131072) (917504) (458752) (131072) (65536) t_178 = true := combine_splitX3 (by decide) c_48 c_177
private def t_179 : TwoVarTree := .splitX2 t_7 t_178
private theorem c_179 : checkTwoVarTree true (786432) (393216) (262144) (131072) (917504) (458752) (131072) (65536) t_179 = true := combine_splitX2 (by decide) c_7 c_178
private def t_180 : TwoVarTree := .splitY2 t_6 t_179
private theorem c_180 : checkTwoVarTree true (786432) (262144) (262144) (262144) (917504) (458752) (131072) (65536) t_180 = true := combine_splitY2 (by decide) c_6 c_179

def s3_tree_169 : TwoVarTree := t_180
theorem s3_cert_169 : checkTwoVarTree true (786432) (262144) (262144) (262144) (917504) (458752) (131072) (65536) s3_tree_169 = true := c_180

end DualSmale
