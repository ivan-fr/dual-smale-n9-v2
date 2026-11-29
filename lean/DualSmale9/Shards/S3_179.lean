import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨117,52⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_0 : checkTwoVarTree true (983040) (425984) (65536) (32768) (327680) (851968) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨64,0⟩ ⟨6,-3⟩ ⟨0,0⟩ 6)
private theorem c_1 : checkTwoVarTree true (950272) (425984) (32768) (32768) (458752) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.leaf ⟨118,51⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨58,27⟩ ⟨64,0⟩ ⟨0,0⟩ 4))
private theorem c_2 : checkTwoVarTree true (950272) (425984) (32768) (32768) (425984) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨181,83⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨118,51⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.leaf ⟨136,-8⟩ ⟨111,-57⟩ ⟨0,0⟩ 2) (.leaf ⟨117,52⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_3 : checkTwoVarTree true (950272) (409600) (32768) (16384) (491520) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨70,35⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.leaf ⟨85,40⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨85,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2))
private theorem c_4 : checkTwoVarTree true (950272) (442368) (32768) (16384) (491520) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (950272) (425984) (32768) (32768) (491520) (884736) (32768) (32768) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (950272) (425984) (32768) (32768) (458752) (884736) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitY3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (950272) (425984) (32768) (32768) (458752) (851968) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (458752) (851968) (65536) (65536) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (983040) (425984) (65536) (32768) (458752) (851968) (65536) (65536) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX3 t_0 t_9
private theorem c_10 : checkTwoVarTree true (983040) (425984) (65536) (32768) (393216) (851968) (131072) (65536) t_10 = true := combine_splitX3 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨57,25⟩ ⟨116,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨101,45⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨51,22⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨51,23⟩ ⟨128,0⟩ ⟨0,0⟩ 8)) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_11 : checkTwoVarTree true (950272) (409600) (32768) (16384) (327680) (950272) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,3⟩ ⟨32,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨28,13⟩ ⟨100,0⟩ ⟨0,0⟩ 5) .skip)) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨44,17⟩ ⟨100,-4⟩ ⟨11,-13⟩ 3)) .skip) .skip) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_12 : checkTwoVarTree true (950272) (409600) (32768) (16384) (327680) (1015808) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (950272) (409600) (32768) (16384) (327680) (983040) (65536) (65536) t_13 = true := combine_splitY3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨51,24⟩ ⟨116,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨51,24⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨51,25⟩ ⟨120,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_14 : checkTwoVarTree true (950272) (442368) (32768) (16384) (327680) (950272) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨28,13⟩ ⟨100,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨14,7⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitY3 (.leaf ⟨28,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))
private theorem c_15 : checkTwoVarTree true (950272) (442368) (32768) (16384) (327680) (1015808) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (950272) (442368) (32768) (16384) (327680) (983040) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (950272) (425984) (32768) (32768) (327680) (983040) (65536) (65536) t_17 = true := combine_splitY2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (327680) (983040) (65536) (65536) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (983040) (425984) (65536) (32768) (327680) (983040) (65536) (65536) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,-18⟩ ⟨105,-68⟩ ⟨9,-31⟩ 4) (.splitY2 (.leaf ⟨101,45⟩ ⟨96,0⟩ ⟨24,-21⟩ 4) (.leaf ⟨101,46⟩ ⟨104,0⟩ ⟨27,-22⟩ 4))) (.splitX3 (.splitY2 (.leaf ⟨69,22⟩ ⟨104,-8⟩ ⟨11,-13⟩ 6) (.leaf ⟨67,27⟩ ⟨110,-6⟩ ⟨11,-12⟩ 4)) (.splitY2 .skip (.leaf ⟨74,26⟩ ⟨108,-8⟩ ⟨15,-16⟩ 3)))) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_20 : checkTwoVarTree true (950272) (409600) (32768) (16384) (425984) (950272) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨51,24⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨51,24⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨51,24⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨7,3⟩ ⟨112,0⟩ ⟨0,0⟩ 2))
private theorem c_21 : checkTwoVarTree true (950272) (442368) (32768) (16384) (425984) (950272) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (950272) (425984) (32768) (32768) (425984) (950272) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨117,53⟩ ⟨104,0⟩ ⟨25,-20⟩ 5) (.leaf ⟨101,46⟩ ⟨94,0⟩ ⟨25,-20⟩ 5)) (.splitY2 .skip (.leaf ⟨103,44⟩ ⟨66,0⟩ ⟨38,-29⟩ 3))) .skip) (.splitY3 (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip))
private theorem c_23 : checkTwoVarTree true (950272) (409600) (32768) (16384) (491520) (950272) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨101,48⟩ ⟨104,0⟩ ⟨25,-20⟩ 6) (.leaf ⟨98,47⟩ ⟨116,0⟩ ⟨25,-19⟩ 3)) (.splitY2 (.leaf ⟨99,46⟩ ⟨92,0⟩ ⟨25,-18⟩ 8) (.leaf ⟨94,47⟩ ⟨100,0⟩ ⟨25,-18⟩ 3))) .skip) (.leaf ⟨7,3⟩ ⟨64,0⟩ ⟨0,0⟩ 2))
private theorem c_24 : checkTwoVarTree true (950272) (442368) (32768) (16384) (491520) (950272) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (950272) (425984) (32768) (32768) (491520) (950272) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (950272) (425984) (32768) (32768) (458752) (950272) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (950272) (425984) (32768) (32768) (458752) (1015808) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (950272) (425984) (32768) (32768) (458752) (983040) (65536) (65536) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .skip
private theorem c_29 : checkTwoVarTree true (1015808) (425984) (32768) (32768) (458752) (983040) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (983040) (425984) (65536) (32768) (458752) (983040) (65536) (65536) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX3 t_19 t_30
private theorem c_31 : checkTwoVarTree true (983040) (425984) (65536) (32768) (393216) (983040) (131072) (65536) t_31 = true := combine_splitX3 (by decide) c_19 c_30
private def t_32 : TwoVarTree := .splitY3 t_10 t_31
private theorem c_32 : checkTwoVarTree true (983040) (425984) (65536) (32768) (393216) (917504) (131072) (131072) t_32 = true := combine_splitY3 (by decide) c_10 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_33 : checkTwoVarTree true (983040) (491520) (65536) (32768) (327680) (851968) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨97,49⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.splitY2 (.leaf ⟨85,43⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip))) (.splitY3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) .skip)))) .skip)
private theorem c_34 : checkTwoVarTree true (983040) (491520) (65536) (32768) (458752) (851968) (65536) (65536) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (983040) (491520) (65536) (32768) (393216) (851968) (131072) (65536) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨51,26⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨14,7⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨14,7⟩ ⟨64,0⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨14,7⟩ ⟨64,0⟩ ⟨0,0⟩ 4) .skip))) (.splitY3 (.splitX3 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨13,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip)) (.splitX3 (.splitX2 (.leaf ⟨12,7⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨14,7⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip)))) .skip)
private theorem c_36 : checkTwoVarTree true (983040) (491520) (65536) (32768) (327680) (983040) (65536) (65536) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨51,26⟩ ⟨128,0⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.leaf ⟨51,26⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨13,7⟩ ⟨160,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨13,7⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) .skip) .skip)
private theorem c_37 : checkTwoVarTree true (983040) (491520) (65536) (32768) (458752) (983040) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (983040) (491520) (65536) (32768) (393216) (983040) (131072) (65536) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY3 t_35 t_38
private theorem c_39 : checkTwoVarTree true (983040) (491520) (65536) (32768) (393216) (917504) (131072) (131072) t_39 = true := combine_splitY3 (by decide) c_35 c_38
private def t_40 : TwoVarTree := .splitY2 t_32 t_39
private theorem c_40 : checkTwoVarTree true (983040) (458752) (65536) (65536) (393216) (917504) (131072) (131072) t_40 = true := combine_splitY2 (by decide) c_32 c_39

def s3_tree_179 : TwoVarTree := t_40
theorem s3_cert_179 : checkTwoVarTree true (983040) (458752) (65536) (65536) (393216) (917504) (131072) (131072) s3_tree_179 = true := c_40

end DualSmale
