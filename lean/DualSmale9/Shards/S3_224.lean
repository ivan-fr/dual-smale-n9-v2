import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨84,-12⟩ ⟨61,-153⟩ ⟨0,0⟩ 3))) .skip))) (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨96,26⟩ ⟨114,-137⟩ ⟨0,0⟩ 4))) .skip)) (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨96,-20⟩ ⟨45,-172⟩ ⟨0,0⟩ 3) (.leaf ⟨22,35⟩ ⟨138,16⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨22,35⟩ ⟨162,10⟩ ⟨1,0⟩ 4)))) (.splitY3 (.splitX3 .skip (.leaf ⟨5,14⟩ ⟨34,3⟩ ⟨0,0⟩ 5)) (.leaf ⟨31,55⟩ ⟨128,0⟩ ⟨0,0⟩ 6)))))))) .skip))
private theorem c_0 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-983040) (458752) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-1015808) (425984) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-950272) (425984) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-950272) (425984) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨17,26⟩ ⟨156,-16⟩ ⟨1,0⟩ 5))) .skip)) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,53⟩ ⟨192,34⟩ ⟨0,1⟩ 4))) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨12,19⟩ ⟨146,0⟩ ⟨1,0⟩ 5)) (.splitY2 (.leaf ⟨12,25⟩ ⟨166,0⟩ ⟨1,0⟩ 4) (.leaf ⟨8,23⟩ ⟨162,16⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨8,19⟩ ⟨148,16⟩ ⟨1,0⟩ 5) (.leaf ⟨14,19⟩ ⟨192,0⟩ ⟨1,0⟩ 3))))))
private theorem c_4 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (409600) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨8,19⟩ ⟨152,8⟩ ⟨1,0⟩ 5) (.leaf ⟨8,21⟩ ⟨176,16⟩ ⟨1,0⟩ 3))))))
private theorem c_5 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (442368) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (425984) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX2 t_3 t_6
private theorem c_7 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-950272) (425984) (32768) (32768) t_7 = true := combine_splitX2 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY2 t_2 t_7
private theorem c_8 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-950272) (425984) (32768) (32768) t_8 = true := combine_splitY2 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .splitX3 t_1 t_8
private theorem c_9 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (425984) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (491520) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (458752) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨19,29⟩ ⟨152,-2⟩ ⟨1,0⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨19,29⟩ ⟨164,-8⟩ ⟨1,0⟩ 4) (.leaf ⟨18,23⟩ ⟨162,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨18,27⟩ ⟨188,8⟩ ⟨1,0⟩ 4)))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨13,26⟩ ⟨174,16⟩ ⟨1,0⟩ 5)))))))) .skip)
private theorem c_12 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-983040) (458752) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨11,29⟩ ⟨64,4⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨24,31⟩ ⟨164,-10⟩ ⟨1,0⟩ 4) (.leaf ⟨19,28⟩ ⟨162,16⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨23,28⟩ ⟨194,-4⟩ ⟨1,0⟩ 3))))) (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨20,30⟩ ⟨194,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨20,36⟩ ⟨194,30⟩ ⟨1,0⟩ 8)) (.splitX3 .skip (.leaf ⟨9,18⟩ ⟨56,0⟩ ⟨0,0⟩ 7))) (.leaf ⟨13,25⟩ ⟨88,4⟩ ⟨0,0⟩ 5))))
private theorem c_13 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (425984) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨20,28⟩ ⟨218,20⟩ ⟨1,0⟩ 5)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5))))
private theorem c_14 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (491520) (65536) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (458752) (65536) (65536) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨19,27⟩ ⟨194,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨10,17⟩ ⟨48,-6⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.splitX2 (.leaf ⟨19,25⟩ ⟨180,4⟩ ⟨1,0⟩ 3) (.leaf ⟨17,27⟩ ⟨216,20⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨9,18⟩ ⟨56,-6⟩ ⟨0,0⟩ 8) (.leaf ⟨17,27⟩ ⟨218,42⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.leaf ⟨18,27⟩ ⟨218,32⟩ ⟨1,0⟩ 5)))
private theorem c_16 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (425984) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨10,18⟩ ⟨218,82⟩ ⟨1,0⟩ 5) (.leaf ⟨10,18⟩ ⟨218,86⟩ ⟨1,0⟩ 2))))
private theorem c_17 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (491520) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (458752) (65536) (65536) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-983040) (458752) (65536) (65536) t_19 = true := combine_splitY2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitX2 t_12 t_19
private theorem c_20 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-983040) (458752) (65536) (65536) t_20 = true := combine_splitX2 (by decide) c_12 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-1015808) (425984) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨17,26⟩ ⟨160,-8⟩ ⟨1,0⟩ 5))) .skip) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨16,27⟩ ⟨170,-12⟩ ⟨1,0⟩ 4) (.leaf ⟨12,23⟩ ⟨168,12⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨10,23⟩ ⟨162,16⟩ ⟨1,0⟩ 4)))))
private theorem c_22 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-950272) (425984) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨13,20⟩ ⟨162,16⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨18,24⟩ ⟨182,0⟩ ⟨1,0⟩ 3) (.leaf ⟨18,24⟩ ⟨206,16⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.leaf ⟨12,25⟩ ⟨172,8⟩ ⟨1,0⟩ 3) (.leaf ⟨9,26⟩ ⟨184,32⟩ ⟨1,0⟩ 3)))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨9,27⟩ ⟨192,44⟩ ⟨1,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)))
private theorem c_23 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-950272) (425984) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-950272) (425984) (32768) (32768) t_24 = true := combine_splitX2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (425984) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))))
private theorem c_26 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (491520) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitY3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (458752) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨15,20⟩ ⟨210,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3))) (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨5,15⟩ ⟨218,90⟩ ⟨1,0⟩ 4))))
private theorem c_28 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (425984) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 .skip (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 6) .skip) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨9,15⟩ ⟨218,50⟩ ⟨1,0⟩ 8)))
private theorem c_29 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (491520) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (458752) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-983040) (458752) (65536) (65536) t_31 = true := combine_splitY2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨17,23⟩ ⟨104,-16⟩ ⟨0,0⟩ 6) (.leaf ⟨9,21⟩ ⟨218,78⟩ ⟨1,0⟩ 4)) (.leaf ⟨4,13⟩ ⟨74,17⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨9,18⟩ ⟨218,66⟩ ⟨1,0⟩ 4) (.leaf ⟨14,21⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨48,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨13,23⟩ ⟨144,-8⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 .skip (.splitX2 (.leaf ⟨6,11⟩ ⟨80,-8⟩ ⟨0,0⟩ 3) .skip))))
private theorem c_32 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-983040) (458752) (65536) (65536) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-983040) (458752) (65536) (65536) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_20 t_33
private theorem c_34 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-983040) (458752) (65536) (65536) t_34 = true := combine_splitY2 (by decide) c_20 c_33
private def t_35 : TwoVarTree := .splitX2 t_11 t_34
private theorem c_35 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-983040) (458752) (65536) (65536) t_35 = true := combine_splitX2 (by decide) c_11 c_34
private def t_36 : TwoVarTree := .splitY2 t_0 t_35
private theorem c_36 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-983040) (458752) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_0 c_35

def s3_tree_224 : TwoVarTree := t_36
theorem s3_cert_224 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-983040) (458752) (65536) (65536) s3_tree_224 = true := c_36

end DualSmale
