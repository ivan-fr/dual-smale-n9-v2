import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (393216) (720896) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (589824) (131072) (65536) (327680) (720896) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))))
private theorem c_2 : checkTwoVarTree true (327680) (720896) (65536) (65536) (327680) (720896) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨12,-55⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨26,57⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨28,53⟩ ⟨144,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 2))))))
private theorem c_3 : checkTwoVarTree true (458752) (720896) (65536) (65536) (327680) (720896) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (393216) (720896) (131072) (65536) (327680) (720896) (65536) (65536) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (393216) (655360) (131072) (131072) (327680) (720896) (65536) (65536) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .skip
private theorem c_6 : checkTwoVarTree true (393216) (589824) (131072) (65536) (458752) (688128) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))
private theorem c_7 : checkTwoVarTree true (327680) (720896) (65536) (65536) (458752) (688128) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨152,-4⟩ ⟨0,0⟩ ⟨49,-122⟩ 2))) (.splitY2 (.leaf ⟨128,-10⟩ ⟨34,-95⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 2)))))
private theorem c_8 : checkTwoVarTree true (458752) (720896) (65536) (65536) (458752) (688128) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (393216) (720896) (131072) (65536) (458752) (688128) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (393216) (655360) (131072) (131072) (458752) (688128) (65536) (32768) t_10 = true := combine_splitY2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .skip
private theorem c_11 : checkTwoVarTree true (393216) (589824) (131072) (65536) (458752) (753664) (65536) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨184,8⟩ ⟨0,0⟩ ⟨5,-10⟩ 6) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨23,74⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨13,24⟩ ⟨0,0⟩ ⟨112,-10⟩ 5)) (.splitY3 (.leaf ⟨14,31⟩ ⟨0,0⟩ ⟨124,0⟩ 3) .skip))))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨13,28⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨26,41⟩ ⟨0,0⟩ ⟨168,-16⟩ 2)) (.splitY3 (.leaf ⟨7,10⟩ ⟨0,0⟩ ⟨40,-4⟩ 2) .skip)))) .skip))
private theorem c_12 : checkTwoVarTree true (327680) (720896) (65536) (65536) (458752) (753664) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨176,-16⟩ ⟨23,-75⟩ ⟨37,-118⟩ 2))) (.splitY2 (.leaf ⟨128,0⟩ ⟨43,-121⟩ ⟨0,0⟩ 2) (.leaf ⟨27,43⟩ ⟨144,-8⟩ ⟨0,0⟩ 2))))
private theorem c_13 : checkTwoVarTree true (458752) (720896) (65536) (65536) (425984) (737280) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,-62⟩ 4) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨61,-139⟩ 2) (.leaf ⟨25,43⟩ ⟨0,0⟩ ⟨144,-16⟩ 3))))
private theorem c_14 : checkTwoVarTree true (458752) (688128) (65536) (32768) (425984) (770048) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨144,-16⟩ ⟨21,-75⟩ ⟨31,-120⟩ 2) (.splitY2 (.leaf ⟨23,51⟩ ⟨0,0⟩ ⟨192,-8⟩ 2) (.leaf ⟨13,32⟩ ⟨8,0⟩ ⟨128,0⟩ 2))) (.splitY3 (.leaf ⟨25,46⟩ ⟨0,0⟩ ⟨184,-8⟩ 6) (.splitY2 (.leafQ3 4) (.leaf ⟨7,12⟩ ⟨0,0⟩ ⟨62,-4⟩ 2))))
private theorem c_15 : checkTwoVarTree true (425984) (753664) (32768) (32768) (425984) (770048) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨41,-121⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨23,43⟩ ⟨56,2⟩ ⟨104,-8⟩ 2) (.leaf ⟨15,40⟩ ⟨156,24⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨25,54⟩ ⟨48,3⟩ ⟨128,0⟩ 2) (.leaf ⟨27,43⟩ ⟨164,-14⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨7,14⟩ ⟨0,0⟩ ⟨54,-2⟩ 2) (.splitX2 (.leafQ3 3) (.leaf ⟨4,6⟩ ⟨27,-1⟩ ⟨0,0⟩ 1)))))
private theorem c_16 : checkTwoVarTree true (491520) (753664) (32768) (32768) (425984) (770048) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (458752) (753664) (65536) (32768) (425984) (770048) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitY2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (458752) (720896) (65536) (65536) (425984) (770048) (32768) (16384) t_18 = true := combine_splitY2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY3 t_13 t_18
private theorem c_19 : checkTwoVarTree true (458752) (720896) (65536) (65536) (425984) (753664) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨7,14⟩ ⟨0,0⟩ ⟨20,0⟩ 3) (.splitY3 (.leaf ⟨31,67⟩ ⟨0,0⟩ ⟨152,16⟩ 1) (.leaf ⟨28,49⟩ ⟨0,0⟩ ⟨136,0⟩ 2))))
private theorem c_20 : checkTwoVarTree true (458752) (688128) (65536) (32768) (491520) (737280) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨13,28⟩ ⟨0,0⟩ ⟨40,0⟩ 1) (.leaf ⟨26,39⟩ ⟨0,0⟩ ⟨152,-16⟩ 3)) (.splitY3 (.leaf ⟨7,10⟩ ⟨0,0⟩ ⟨36,-4⟩ 2) (.leaf ⟨16,39⟩ ⟨0,0⟩ ⟨144,16⟩ 3)))
private theorem c_21 : checkTwoVarTree true (425984) (753664) (32768) (32768) (491520) (737280) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨45,-120⟩ ⟨0,0⟩ 2) (.leaf ⟨26,41⟩ ⟨23,0⟩ ⟨120,-8⟩ 3)) (.splitY3 (.leaf ⟨14,20⟩ ⟨5,0⟩ ⟨60,-4⟩ 3) (.splitY2 (.leaf ⟨28,41⟩ ⟨15,-1⟩ ⟨128,-8⟩ 2) (.leaf ⟨28,41⟩ ⟨32,-2⟩ ⟨128,-8⟩ 2))))
private theorem c_22 : checkTwoVarTree true (491520) (753664) (32768) (32768) (491520) (737280) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (458752) (753664) (65536) (32768) (491520) (737280) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (458752) (720896) (65536) (65536) (491520) (737280) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨83,-169⟩ 2) .skip) .skip))
private theorem c_25 : checkTwoVarTree true (458752) (688128) (65536) (32768) (491520) (770048) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨15,39⟩ ⟨0,0⟩ ⟨160,20⟩ 5) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.leaf ⟨16,23⟩ ⟨0,0⟩ ⟨112,-8⟩ 4) .skip))
private theorem c_26 : checkTwoVarTree true (425984) (753664) (32768) (32768) (491520) (770048) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨13,23⟩ ⟨2,0⟩ ⟨82,-2⟩ 2) (.leaf ⟨15,39⟩ ⟨18,4⟩ ⟨130,20⟩ 2)) (.splitY2 (.leaf ⟨15,40⟩ ⟨0,0⟩ ⟨152,16⟩ 2) (.leaf ⟨15,24⟩ ⟨0,0⟩ ⟨112,-8⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨16,39⟩ ⟨0,0⟩ ⟨136,18⟩ 2) (.leaf ⟨16,23⟩ ⟨0,0⟩ ⟨102,-8⟩ 2)) (.splitY2 (.leafQ3 4) (.leaf ⟨4,6⟩ ⟨0,0⟩ ⟨30,-1⟩ 3))))
private theorem c_27 : checkTwoVarTree true (491520) (753664) (32768) (32768) (491520) (770048) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (458752) (753664) (65536) (32768) (491520) (770048) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (458752) (720896) (65536) (65536) (491520) (770048) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY3 t_24 t_29
private theorem c_30 : checkTwoVarTree true (458752) (720896) (65536) (65536) (491520) (753664) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitX3 t_19 t_30
private theorem c_31 : checkTwoVarTree true (458752) (720896) (65536) (65536) (458752) (753664) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_19 c_30
private def t_32 : TwoVarTree := .splitX2 t_12 t_31
private theorem c_32 : checkTwoVarTree true (393216) (720896) (131072) (65536) (458752) (753664) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_12 c_31
private def t_33 : TwoVarTree := .splitY2 t_11 t_32
private theorem c_33 : checkTwoVarTree true (393216) (655360) (131072) (131072) (458752) (753664) (65536) (32768) t_33 = true := combine_splitY2 (by decide) c_11 c_32
private def t_34 : TwoVarTree := .splitY3 t_10 t_33
private theorem c_34 : checkTwoVarTree true (393216) (655360) (131072) (131072) (458752) (720896) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_10 c_33
private def t_35 : TwoVarTree := .splitX3 t_5 t_34
private theorem c_35 : checkTwoVarTree true (393216) (655360) (131072) (131072) (393216) (720896) (131072) (65536) t_35 = true := combine_splitX3 (by decide) c_5 c_34
private def t_36 : TwoVarTree := .splitX2 t_0 t_35
private theorem c_36 : checkTwoVarTree true (262144) (655360) (262144) (131072) (393216) (720896) (131072) (65536) t_36 = true := combine_splitX2 (by decide) c_0 c_35

def s3_tree_326 : TwoVarTree := t_36
theorem s3_cert_326 : checkTwoVarTree true (262144) (655360) (262144) (131072) (393216) (720896) (131072) (65536) s3_tree_326 = true := c_36

end DualSmale
