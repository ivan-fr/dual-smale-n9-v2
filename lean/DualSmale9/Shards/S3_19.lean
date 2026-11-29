import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-524288) (262144) (524288) (262144) (262144) (262144) (262144) (262144) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (655360) (131072) (131072) (131072) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip)))
private theorem c_2 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (65536) (131072) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 .skip (.leaf ⟨192,-16⟩ ⟨0,0⟩ ⟨7,-3⟩ 2))) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 .skip (.leaf ⟨192,-16⟩ ⟨0,0⟩ ⟨7,-3⟩ 2))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 .skip (.leaf ⟨184,-16⟩ ⟨0,0⟩ ⟨7,-3⟩ 2)))))
private theorem c_3 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (196608) (131072) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (131072) (131072) (131072) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (786432) (131072) (262144) (131072) t_5 = true := combine_splitX3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))))
private theorem c_6 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (655360) (393216) (131072) (131072) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,-4⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-5⟩ 6))) .skip)
private theorem c_7 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (917504) (327680) (131072) (65536) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_8 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (327680) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.leaf ⟨176,0⟩ ⟨0,0⟩ ⟨11,-4⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨160,-16⟩ ⟨0,0⟩ ⟨25,-12⟩ 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_9 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (983040) (327680) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (917504) (327680) (131072) (65536) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-1⟩ 3)) .skip)
private theorem c_11 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (917504) (327680) (131072) (65536) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (917504) (327680) (131072) (65536) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_7 t_12
private theorem c_13 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (327680) (131072) (65536) t_13 = true := combine_splitY2 (by decide) c_7 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨69,38⟩ ⟨0,0⟩ ⟨48,0⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨83,-51⟩ 5))))
private theorem c_14 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (851968) (425984) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨91,64⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨99,-81⟩ 3))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip))
private theorem c_15 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (851968) (491520) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨25,18⟩ ⟨0,0⟩ ⟨32,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨91,-90⟩ 8)) (.splitY3 (.leafQ3 6) (.splitY2 (.leafQ3 3) (.leafQ3 3)))) (.splitX3 (.splitY3 (.leaf ⟨16,0⟩ ⟨0,0⟩ ⟨11,-8⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨92,-89⟩ 7)) .skip))
private theorem c_16 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (851968) (491520) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (851968) (491520) (65536) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY3 t_14 t_17
private theorem c_18 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (851968) (458752) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 6) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) .skip) .skip)))
private theorem c_19 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (983040) (458752) (65536) (65536) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (917504) (458752) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (917504) (458752) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (917504) (458752) (131072) (65536) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_23 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (851968) (425984) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_24 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (851968) (425984) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (425984) (65536) (32768) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨94,-87⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨91,-90⟩ 4)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨95,-85⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨93,-88⟩ 4)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_26 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (851968) (491520) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨94,-87⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨91,-90⟩ 3) (.splitX2 .skip (.leafQ3 3)))) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_27 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (851968) (491520) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨96,-85⟩ 3) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨93,-88⟩ 4) (.splitX2 (.leafQ3 3) (.leafQ3 3)))) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_28 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (851968) (491520) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (851968) (491520) (65536) (32768) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (491520) (65536) (32768) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (458752) (65536) (65536) t_31 = true := combine_splitY3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))))
private theorem c_32 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (983040) (458752) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (917504) (458752) (131072) (65536) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leafQ3 2) .skip)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨97,-84⟩ 3) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip))) .skip) .skip))) .skip)
private theorem c_34 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (917504) (458752) (131072) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (917504) (458752) (131072) (65536) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_22 t_35
private theorem c_36 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (458752) (131072) (65536) t_36 = true := combine_splitY2 (by decide) c_22 c_35
private def t_37 : TwoVarTree := .splitY3 t_13 t_36
private theorem c_37 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (393216) (131072) (131072) t_37 = true := combine_splitY3 (by decide) c_13 c_36
private def t_38 : TwoVarTree := .splitX3 t_6 t_37
private theorem c_38 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (786432) (393216) (262144) (131072) t_38 = true := combine_splitX3 (by decide) c_6 c_37
private def t_39 : TwoVarTree := .splitY3 t_5 t_38
private theorem c_39 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (786432) (262144) (262144) (262144) t_39 = true := combine_splitY3 (by decide) c_5 c_38
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree true (-262144) (262144) (262144) (262144) (786432) (262144) (262144) (262144) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-524288) (262144) (524288) (262144) (786432) (262144) (262144) (262144) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX3 t_0 t_41
private theorem c_42 : checkTwoVarTree true (-524288) (262144) (524288) (262144) (524288) (262144) (524288) (262144) t_42 = true := combine_splitX3 (by decide) c_0 c_41

def s3_tree_19 : TwoVarTree := t_42
theorem s3_cert_19 : checkTwoVarTree true (-524288) (262144) (524288) (262144) (524288) (262144) (524288) (262144) s3_tree_19 = true := c_42

end DualSmale
