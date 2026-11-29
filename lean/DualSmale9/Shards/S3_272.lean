import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (-393216) (655360) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-393216) (589824) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (393216) (589824) (131072) (65536) (-458752) (720896) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨3,128⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip))) (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)))))))
private theorem c_3 : checkTwoVarTree true (327680) (720896) (65536) (65536) (-458752) (720896) (65536) (65536) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨35,113⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨120,0⟩ ⟨51,-180⟩ ⟨-12,-10⟩ 6))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))))
private theorem c_4 : checkTwoVarTree true (458752) (688128) (65536) (32768) (-458752) (720896) (65536) (65536) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨15,125⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨104,-8⟩ ⟨20,-209⟩ ⟨-12,-9⟩ 3)))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_5 : checkTwoVarTree true (425984) (737280) (32768) (16384) (-458752) (720896) (65536) (65536) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_6 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-458752) (688128) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨5,-128⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨17,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.splitX2 (.leaf ⟨9,77⟩ ⟨218,12⟩ ⟨8,-13⟩ 3) (.leaf ⟨13,41⟩ ⟨218,2⟩ ⟨5,-6⟩ 2)))))
private theorem c_7 : checkTwoVarTree true (409600) (770048) (16384) (16384) (-491520) (753664) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,88⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨7,86⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨6,16⟩ ⟨212,0⟩ ⟨0,-3⟩ 3) (.splitX3 (.leaf ⟨1,37⟩ ⟨218,24⟩ ⟨4,-4⟩ 5) (.leaf ⟨3,10⟩ ⟨154,12⟩ ⟨0,-3⟩ 3))))
private theorem c_8 : checkTwoVarTree true (442368) (770048) (16384) (16384) (-491520) (753664) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-491520) (753664) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨16,0⟩ ⟨1,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 4))
private theorem c_10 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-425984) (753664) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-458752) (753664) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitY3 t_6 t_11
private theorem c_12 : checkTwoVarTree true (425984) (770048) (32768) (16384) (-458752) (720896) (65536) (65536) t_12 = true := combine_splitY3 (by decide) c_6 c_11
private def t_13 : TwoVarTree := .splitY2 t_5 t_12
private theorem c_13 : checkTwoVarTree true (425984) (753664) (32768) (32768) (-458752) (720896) (65536) (65536) t_13 = true := combine_splitY2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_14 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-458752) (688128) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨24,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨13,26⟩ ⟨86,-26⟩ ⟨0,-4⟩ 2)) (.leaf ⟨6,21⟩ ⟨32,0⟩ ⟨0,0⟩ 3))))
private theorem c_15 : checkTwoVarTree true (475136) (737280) (16384) (16384) (-491520) (753664) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨15,-59⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 .skip (.leaf ⟨17,82⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,43⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨8,59⟩ ⟨136,16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,30⟩ ⟨218,28⟩ ⟨2,-3⟩ 4)))
private theorem c_16 : checkTwoVarTree true (507904) (737280) (16384) (16384) (-491520) (753664) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-491520) (753664) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 2))
private theorem c_18 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-425984) (753664) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-458752) (753664) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY3 t_14 t_19
private theorem c_20 : checkTwoVarTree true (491520) (737280) (32768) (16384) (-458752) (720896) (65536) (65536) t_20 = true := combine_splitY3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨23,-126⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_21 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-458752) (688128) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,30⟩ ⟨68,-4⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨11,42⟩ ⟨218,12⟩ ⟨4,-6⟩ 5) (.leaf ⟨6,15⟩ ⟨212,28⟩ ⟨1,-3⟩ 3))) (.splitY3 (.leaf ⟨8,23⟩ ⟨190,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨3,11⟩ ⟨212,42⟩ ⟨0,-3⟩ 4) (.leaf ⟨4,11⟩ ⟨216,32⟩ ⟨0,-3⟩ 3)) (.leaf ⟨2,3⟩ ⟨112,-8⟩ ⟨0,-1⟩ 7))))
private theorem c_22 : checkTwoVarTree true (475136) (770048) (16384) (16384) (-491520) (753664) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨164,-32⟩ ⟨0,-1⟩ 3) (.leaf ⟨10,16⟩ ⟨218,-6⟩ ⟨1,-3⟩ 3)) (.splitY3 (.leaf ⟨2,12⟩ ⟨188,52⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨4,4⟩ ⟨126,-14⟩ ⟨0,-1⟩ 4) (.leaf ⟨2,10⟩ ⟨160,44⟩ ⟨0,-1⟩ 3))))
private theorem c_23 : checkTwoVarTree true (507904) (770048) (16384) (16384) (-491520) (753664) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-491520) (753664) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 2) (.leaf ⟨7,20⟩ ⟨64,0⟩ ⟨0,0⟩ 3))
private theorem c_25 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-425984) (753664) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-458752) (753664) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (491520) (770048) (32768) (16384) (-458752) (720896) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY2 t_20 t_27
private theorem c_28 : checkTwoVarTree true (491520) (753664) (32768) (32768) (-458752) (720896) (65536) (65536) t_28 = true := combine_splitY2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitX2 t_13 t_28
private theorem c_29 : checkTwoVarTree true (458752) (753664) (65536) (32768) (-458752) (720896) (65536) (65536) t_29 = true := combine_splitX2 (by decide) c_13 c_28
private def t_30 : TwoVarTree := .splitY2 t_4 t_29
private theorem c_30 : checkTwoVarTree true (458752) (720896) (65536) (65536) (-458752) (720896) (65536) (65536) t_30 = true := combine_splitY2 (by decide) c_4 c_29
private def t_31 : TwoVarTree := .splitX2 t_3 t_30
private theorem c_31 : checkTwoVarTree true (393216) (720896) (131072) (65536) (-458752) (720896) (65536) (65536) t_31 = true := combine_splitX2 (by decide) c_3 c_30
private def t_32 : TwoVarTree := .splitY2 t_2 t_31
private theorem c_32 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-458752) (720896) (65536) (65536) t_32 = true := combine_splitY2 (by decide) c_2 c_31
private def t_33 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))))
private theorem c_33 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-327680) (720896) (65536) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-393216) (720896) (131072) (65536) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY3 t_1 t_34
private theorem c_35 : checkTwoVarTree true (393216) (655360) (131072) (131072) (-393216) (655360) (131072) (131072) t_35 = true := combine_splitY3 (by decide) c_1 c_34
private def t_36 : TwoVarTree := .splitX2 t_0 t_35
private theorem c_36 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-393216) (655360) (131072) (131072) t_36 = true := combine_splitX2 (by decide) c_0 c_35

def s3_tree_272 : TwoVarTree := t_36
theorem s3_cert_272 : checkTwoVarTree true (262144) (655360) (262144) (131072) (-393216) (655360) (131072) (131072) s3_tree_272 = true := c_36

end DualSmale
