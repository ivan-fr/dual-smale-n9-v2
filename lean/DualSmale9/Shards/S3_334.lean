import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (131072) (983040) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (589824) (131072) (65536) (65536) (983040) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (327680) (720896) (65536) (65536) (65536) (983040) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (458752) (688128) (65536) (32768) (32768) (950272) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree true (425984) (753664) (32768) (32768) (32768) (950272) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨88,-4⟩ ⟨0,0⟩ 5))))) (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨92,-4⟩ ⟨0,0⟩ 5))))))
private theorem c_5 : checkTwoVarTree true (491520) (737280) (32768) (16384) (32768) (933888) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨112,-8⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨4,11⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨140,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨120,-4⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨4,11⟩ ⟨120,8⟩ ⟨0,0⟩ 5) (.leaf ⟨5,11⟩ ⟨148,0⟩ ⟨0,0⟩ 3)))))
private theorem c_6 : checkTwoVarTree true (475136) (770048) (16384) (16384) (32768) (933888) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨108,4⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨120,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,11⟩ ⟨136,0⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_7 : checkTwoVarTree true (507904) (770048) (16384) (16384) (32768) (933888) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree true (491520) (770048) (32768) (16384) (32768) (933888) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (491520) (753664) (32768) (32768) (32768) (933888) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (491520) (753664) (32768) (32768) (32768) (966656) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (491520) (753664) (32768) (32768) (32768) (950272) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_4 t_11
private theorem c_12 : checkTwoVarTree true (458752) (753664) (65536) (32768) (32768) (950272) (32768) (32768) t_12 = true := combine_splitX2 (by decide) c_4 c_11
private def t_13 : TwoVarTree := .splitY2 t_3 t_12
private theorem c_13 : checkTwoVarTree true (458752) (720896) (65536) (65536) (32768) (950272) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_3 c_12
private def t_14 : TwoVarTree := .skip
private theorem c_14 : checkTwoVarTree true (458752) (688128) (65536) (32768) (98304) (950272) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (425984) (753664) (32768) (32768) (98304) (950272) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (491520) (737280) (32768) (16384) (98304) (933888) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 .skip (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨5,11⟩ ⟨176,16⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨5,11⟩ ⟨156,0⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨160,4⟩ ⟨0,0⟩ 4)))))
private theorem c_17 : checkTwoVarTree true (475136) (770048) (16384) (16384) (98304) (933888) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨124,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,11⟩ ⟨142,2⟩ ⟨0,0⟩ 6)) (.splitX2 .skip (.splitY2 (.leaf ⟨5,11⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨160,32⟩ ⟨0,0⟩ 3)))) (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨184,32⟩ ⟨0,0⟩ 4) (.leaf ⟨2,3⟩ ⟨50,-2⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,11⟩ ⟨176,32⟩ ⟨0,0⟩ 5) (.leaf ⟨8,11⟩ ⟨184,-8⟩ ⟨0,0⟩ 3))))
private theorem c_18 : checkTwoVarTree true (507904) (770048) (16384) (16384) (98304) (933888) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (491520) (770048) (32768) (16384) (98304) (933888) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (491520) (753664) (32768) (32768) (98304) (933888) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (491520) (753664) (32768) (32768) (98304) (966656) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (491520) (753664) (32768) (32768) (98304) (950272) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_15 t_22
private theorem c_23 : checkTwoVarTree true (458752) (753664) (65536) (32768) (98304) (950272) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_15 c_22
private def t_24 : TwoVarTree := .splitY2 t_14 t_23
private theorem c_24 : checkTwoVarTree true (458752) (720896) (65536) (65536) (98304) (950272) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_14 c_23
private def t_25 : TwoVarTree := .splitX3 t_13 t_24
private theorem c_25 : checkTwoVarTree true (458752) (720896) (65536) (65536) (65536) (950272) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_13 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree true (458752) (720896) (65536) (65536) (65536) (1015808) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (458752) (720896) (65536) (65536) (65536) (983040) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_2 t_27
private theorem c_28 : checkTwoVarTree true (393216) (720896) (131072) (65536) (65536) (983040) (65536) (65536) t_28 = true := combine_splitX2 (by decide) c_2 c_27
private def t_29 : TwoVarTree := .splitY2 t_1 t_28
private theorem c_29 : checkTwoVarTree true (393216) (655360) (131072) (131072) (65536) (983040) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_1 c_28
private def t_30 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨160,16⟩ ⟨0,0⟩ 6)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨152,32⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨8,11⟩ ⟨176,-8⟩ ⟨0,0⟩ 3))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨6,11⟩ ⟨168,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨5,11⟩ ⟨144,24⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))))) .skip) .skip)))) .skip)))
private theorem c_30 : checkTwoVarTree true (393216) (655360) (131072) (131072) (196608) (983040) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (393216) (655360) (131072) (131072) (131072) (983040) (131072) (65536) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX2 t_0 t_31
private theorem c_32 : checkTwoVarTree true (262144) (655360) (262144) (131072) (131072) (983040) (131072) (65536) t_32 = true := combine_splitX2 (by decide) c_0 c_31

def s3_tree_334 : TwoVarTree := t_32
theorem s3_cert_334 : checkTwoVarTree true (262144) (655360) (262144) (131072) (131072) (983040) (131072) (65536) s3_tree_334 = true := c_32

end DualSmale
