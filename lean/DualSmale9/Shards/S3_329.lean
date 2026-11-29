import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (131072) (655360) (131072) (131072) (131072) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leaf ⟨200,-16⟩ ⟨0,0⟩ ⟨-1,-3⟩ 4) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))))
private theorem c_1 : checkTwoVarTree true (393216) (655360) (131072) (131072) (65536) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree true (393216) (589824) (131072) (65536) (65536) (884736) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-25,-86⟩ 3)))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-23,-93⟩ 4) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))))))) .skip)
private theorem c_3 : checkTwoVarTree true (327680) (720896) (65536) (65536) (32768) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-12,-63⟩ 3)))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-19,-127⟩ 4) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨-7,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-16,-127⟩ 2)))))))) .skip)
private theorem c_4 : checkTwoVarTree true (327680) (720896) (65536) (65536) (98304) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (327680) (720896) (65536) (65536) (65536) (884736) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨15,37⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨11,21⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨15,21⟩ ⟨128,-28⟩ ⟨0,0⟩ 4) (.leaf ⟨11,20⟩ ⟨130,-16⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,20⟩ ⟨140,-8⟩ ⟨0,0⟩ 3)))))))))
private theorem c_6 : checkTwoVarTree true (458752) (688128) (65536) (32768) (32768) (884736) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-55⟩ 4)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-57⟩ 3) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨15,-62⟩ ⟨0,0⟩ 3))))) (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨37,-4⟩ ⟨0,0⟩ 4)))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,10⟩ ⟨77,-8⟩ ⟨0,0⟩ 5)))))))))
private theorem c_7 : checkTwoVarTree true (458752) (688128) (65536) (32768) (98304) (884736) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (458752) (688128) (65536) (32768) (65536) (884736) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 2) .skip))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.leaf ⟨10,21⟩ ⟨160,0⟩ ⟨0,0⟩ 3))) .skip))))
private theorem c_9 : checkTwoVarTree true (425984) (737280) (32768) (16384) (65536) (884736) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 3) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨78,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨84,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨7,22⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))))
private theorem c_10 : checkTwoVarTree true (409600) (770048) (16384) (16384) (32768) (884736) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.leaf ⟨9,20⟩ ⟨176,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨72,-4⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,22⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨9,22⟩ ⟨160,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_11 : checkTwoVarTree true (442368) (761856) (16384) (8192) (32768) (884736) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.leaf ⟨4,11⟩ ⟨112,8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨96,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨120,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨4,11⟩ ⟨104,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨128,8⟩ ⟨0,0⟩ 3))))
private theorem c_12 : checkTwoVarTree true (442368) (778240) (16384) (8192) (32768) (884736) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (442368) (770048) (16384) (16384) (32768) (884736) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (425984) (770048) (32768) (16384) (32768) (884736) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.leaf ⟨4,11⟩ ⟨80,0⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨112,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨4,11⟩ ⟨82,-8⟩ ⟨0,0⟩ 7) (.leaf ⟨4,11⟩ ⟨100,-12⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨104,-8⟩ ⟨0,0⟩ 4))))))
private theorem c_15 : checkTwoVarTree true (409600) (770048) (16384) (16384) (98304) (884736) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨5,11⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨104,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨9,22⟩ ⟨164,-12⟩ ⟨0,0⟩ 6)) (.leaf ⟨5,11⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨102,-12⟩ ⟨0,0⟩ 4)))))
private theorem c_16 : checkTwoVarTree true (442368) (761856) (16384) (8192) (98304) (884736) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.leaf ⟨7,12⟩ ⟨136,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨108,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨5,11⟩ ⟨140,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨4,11⟩ ⟨100,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨126,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,11⟩ ⟨144,0⟩ ⟨0,0⟩ 4))))
private theorem c_17 : checkTwoVarTree true (442368) (778240) (16384) (8192) (98304) (884736) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (442368) (770048) (16384) (16384) (98304) (884736) (32768) (32768) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_15 t_18
private theorem c_19 : checkTwoVarTree true (425984) (770048) (32768) (16384) (98304) (884736) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitX3 t_14 t_19
private theorem c_20 : checkTwoVarTree true (425984) (770048) (32768) (16384) (65536) (884736) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_14 c_19
private def t_21 : TwoVarTree := .splitY2 t_9 t_20
private theorem c_21 : checkTwoVarTree true (425984) (753664) (32768) (32768) (65536) (884736) (65536) (32768) t_21 = true := combine_splitY2 (by decide) c_9 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,21⟩ ⟨120,-4⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨42,0⟩ ⟨0,0⟩ 4))))) (.splitY3 (.leaf ⟨1,2⟩ ⟨16,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨76,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,21⟩ ⟨158,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨80,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,22⟩ ⟨174,0⟩ ⟨0,0⟩ 5)))))
private theorem c_22 : checkTwoVarTree true (475136) (737280) (16384) (16384) (32768) (884736) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.leaf ⟨11,20⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨10,21⟩ ⟨136,-8⟩ ⟨0,0⟩ 7) (.leaf ⟨11,21⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨10,21⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨11,21⟩ ⟨186,0⟩ ⟨0,0⟩ 3))))
private theorem c_23 : checkTwoVarTree true (507904) (729088) (16384) (8192) (32768) (884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY3 (.leaf ⟨8,11⟩ ⟨96,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨96,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,10⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,10⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨128,16⟩ ⟨0,0⟩ 2))))
private theorem c_24 : checkTwoVarTree true (507904) (745472) (16384) (8192) (32768) (884736) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (507904) (737280) (16384) (16384) (32768) (884736) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (491520) (737280) (32768) (16384) (32768) (884736) (32768) (32768) t_26 = true := combine_splitX2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨9,17⟩ ⟨112,0⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨1,2⟩ ⟨16,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨84,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨9,22⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,22⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_27 : checkTwoVarTree true (475136) (737280) (16384) (16384) (98304) (884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.leaf ⟨11,22⟩ ⟨160,8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨10,21⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨11,21⟩ ⟨194,8⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨11,21⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨11,21⟩ ⟨200,8⟩ ⟨0,0⟩ 5))))
private theorem c_28 : checkTwoVarTree true (507904) (729088) (16384) (8192) (98304) (884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨8,11⟩ ⟨104,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨1,2⟩ ⟨22,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨120,16⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,10⟩ ⟨112,8⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨120,16⟩ ⟨0,0⟩ 3))))
private theorem c_29 : checkTwoVarTree true (507904) (745472) (16384) (8192) (98304) (884736) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (507904) (737280) (16384) (16384) (98304) (884736) (32768) (32768) t_30 = true := combine_splitY2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (491520) (737280) (32768) (16384) (98304) (884736) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitX3 t_26 t_31
private theorem c_32 : checkTwoVarTree true (491520) (737280) (32768) (16384) (65536) (884736) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_26 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,11⟩ ⟨116,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨96,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨136,8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,10⟩ ⟨100,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨144,16⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨7,14⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_33 : checkTwoVarTree true (475136) (770048) (16384) (16384) (32768) (884736) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨2,3⟩ ⟨44,0⟩ ⟨0,0⟩ 3))
private theorem c_34 : checkTwoVarTree true (507904) (770048) (16384) (16384) (32768) (884736) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (491520) (770048) (32768) (16384) (32768) (884736) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨7,11⟩ ⟨112,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨106,-6⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨144,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨4,11⟩ ⟨104,4⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨132,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,11⟩ ⟨144,8⟩ ⟨0,0⟩ 3))))
private theorem c_36 : checkTwoVarTree true (475136) (761856) (16384) (8192) (98304) (884736) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,11⟩ ⟨160,16⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨144,16⟩ ⟨0,0⟩ 3)))
private theorem c_37 : checkTwoVarTree true (475136) (778240) (16384) (8192) (98304) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (475136) (770048) (16384) (16384) (98304) (884736) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨112,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨8,11⟩ ⟨144,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨2,3⟩ ⟨40,0⟩ ⟨0,0⟩ 3))
private theorem c_39 : checkTwoVarTree true (507904) (770048) (16384) (16384) (98304) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (491520) (770048) (32768) (16384) (98304) (884736) (32768) (32768) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitX3 t_35 t_40
private theorem c_41 : checkTwoVarTree true (491520) (770048) (32768) (16384) (65536) (884736) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitY2 t_32 t_41
private theorem c_42 : checkTwoVarTree true (491520) (753664) (32768) (32768) (65536) (884736) (65536) (32768) t_42 = true := combine_splitY2 (by decide) c_32 c_41
private def t_43 : TwoVarTree := .splitX2 t_21 t_42
private theorem c_43 : checkTwoVarTree true (458752) (753664) (65536) (32768) (65536) (884736) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_21 c_42
private def t_44 : TwoVarTree := .splitY2 t_8 t_43
private theorem c_44 : checkTwoVarTree true (458752) (720896) (65536) (65536) (65536) (884736) (65536) (32768) t_44 = true := combine_splitY2 (by decide) c_8 c_43
private def t_45 : TwoVarTree := .splitX2 t_5 t_44
private theorem c_45 : checkTwoVarTree true (393216) (720896) (131072) (65536) (65536) (884736) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_5 c_44
private def t_46 : TwoVarTree := .splitY2 t_2 t_45
private theorem c_46 : checkTwoVarTree true (393216) (655360) (131072) (131072) (65536) (884736) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_2 c_45
private def t_47 : TwoVarTree := .splitY3 t_1 t_46
private theorem c_47 : checkTwoVarTree true (393216) (655360) (131072) (131072) (65536) (851968) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_1 c_46
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree true (393216) (589824) (131072) (65536) (196608) (851968) (65536) (65536) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,-128⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨7,-128⟩ 2) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨3,24⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leafQ3 4))))))))))
private theorem c_49 : checkTwoVarTree true (327680) (720896) (65536) (65536) (196608) (819200) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-12,-127⟩ 3)) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨1,65⟩ ⟨0,0⟩ ⟨128,0⟩ 7) .skip)))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-128⟩ 4))) .skip)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,21⟩ ⟨0,0⟩ ⟨64,0⟩ 6))) .skip) .skip))) .skip))
private theorem c_50 : checkTwoVarTree true (327680) (720896) (65536) (65536) (196608) (884736) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (327680) (720896) (65536) (65536) (196608) (851968) (65536) (65536) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 3)))))))
private theorem c_52 : checkTwoVarTree true (458752) (688128) (65536) (32768) (196608) (819200) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨5,13⟩ ⟨56,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,24⟩ ⟨112,0⟩ ⟨15,-4⟩ 3))))))
private theorem c_53 : checkTwoVarTree true (425984) (737280) (32768) (16384) (196608) (819200) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 2) (.leaf ⟨7,16⟩ ⟨80,0⟩ ⟨0,0⟩ 3))
private theorem c_54 : checkTwoVarTree true (425984) (770048) (32768) (16384) (163840) (819200) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨13,24⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,16⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 2) (.splitX2 (.splitX3 (.leaf ⟨3,23⟩ ⟨0,0⟩ ⟨120,2⟩ 5) (.leaf ⟨1,6⟩ ⟨0,0⟩ ⟨36,0⟩ 4)) (.leaf ⟨7,19⟩ ⟨136,16⟩ ⟨0,0⟩ 2)))))
private theorem c_55 : checkTwoVarTree true (425984) (770048) (32768) (16384) (229376) (819200) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (425984) (770048) (32768) (16384) (196608) (819200) (65536) (32768) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitY2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (425984) (753664) (32768) (32768) (196608) (819200) (65536) (32768) t_57 = true := combine_splitY2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3)) (.leaf ⟨44,-12⟩ ⟨35,-197⟩ ⟨0,0⟩ 2)) (.leaf ⟨44,-16⟩ ⟨34,-199⟩ ⟨0,0⟩ 5)))
private theorem c_58 : checkTwoVarTree true (491520) (737280) (32768) (16384) (196608) (819200) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨15,24⟩ ⟨152,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨18,-2⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨15,24⟩ ⟨160,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨2,3⟩ ⟨20,-1⟩ ⟨0,0⟩ 2)))
private theorem c_59 : checkTwoVarTree true (491520) (770048) (32768) (16384) (196608) (819200) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (491520) (753664) (32768) (32768) (196608) (819200) (65536) (32768) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (458752) (753664) (65536) (32768) (196608) (819200) (65536) (32768) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitY2 t_52 t_61
private theorem c_62 : checkTwoVarTree true (458752) (720896) (65536) (65536) (196608) (819200) (65536) (32768) t_62 = true := combine_splitY2 (by decide) c_52 c_61
private def t_63 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,-28⟩ 2) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 4) (.leaf ⟨4,7⟩ ⟨48,0⟩ ⟨0,0⟩ 4))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨5,8⟩ ⟨52,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨11,19⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,19⟩ ⟨144,0⟩ ⟨0,0⟩ 3)))))) .skip))
private theorem c_63 : checkTwoVarTree true (458752) (688128) (65536) (32768) (163840) (884736) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,21⟩ ⟨160,0⟩ ⟨0,0⟩ 3)))) (.splitX2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-25,-126⟩ 3) .skip)))
private theorem c_64 : checkTwoVarTree true (425984) (737280) (32768) (16384) (163840) (868352) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨4,11⟩ ⟨88,4⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨4,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨112,8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨4,11⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.leaf ⟨4,11⟩ ⟨120,16⟩ ⟨0,0⟩ 3))))
private theorem c_65 : checkTwoVarTree true (409600) (770048) (16384) (16384) (163840) (868352) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨5,11⟩ ⟨104,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨5,11⟩ ⟨104,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨104,8⟩ ⟨0,0⟩ 2))) (.leaf ⟨7,14⟩ ⟨144,0⟩ ⟨0,0⟩ 4))
private theorem c_66 : checkTwoVarTree true (442368) (770048) (16384) (16384) (163840) (868352) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (425984) (770048) (32768) (16384) (163840) (868352) (32768) (16384) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_64 t_67
private theorem c_68 : checkTwoVarTree true (425984) (753664) (32768) (32768) (163840) (868352) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨4,11⟩ ⟨136,8⟩ ⟨0,0⟩ 2) .skip)))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨106,-8⟩ ⟨0,0⟩ 7))) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨4,11⟩ ⟨132,16⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨4,11⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨5,11⟩ ⟨144,0⟩ ⟨0,0⟩ 5))))) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨128,8⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨152,16⟩ ⟨0,0⟩ 3)))))))
private theorem c_69 : checkTwoVarTree true (425984) (753664) (32768) (32768) (163840) (901120) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (425984) (753664) (32768) (32768) (163840) (884736) (32768) (32768) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨9,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨10,17⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨9,21⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨10,21⟩ ⟨144,8⟩ ⟨0,0⟩ 3))) .skip) (.splitY3 (.splitX3 (.leaf ⟨3,5⟩ ⟨47,0⟩ ⟨0,0⟩ 4) (.leaf ⟨5,11⟩ ⟨92,8⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,2⟩ ⟨20,0⟩ ⟨0,0⟩ 4))) (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨5,11⟩ ⟨112,16⟩ ⟨0,0⟩ 2) .skip))))))
private theorem c_71 : checkTwoVarTree true (475136) (737280) (16384) (16384) (163840) (884736) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.leaf ⟨12,19⟩ ⟨160,0⟩ ⟨0,0⟩ 8) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨11,21⟩ ⟨176,0⟩ ⟨0,0⟩ 7)) (.splitY2 (.leaf ⟨12,21⟩ ⟨188,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨3,5⟩ ⟨54,2⟩ ⟨0,0⟩ 3))) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,5⟩ ⟨52,0⟩ ⟨0,0⟩ 4)))))
private theorem c_72 : checkTwoVarTree true (507904) (729088) (16384) (8192) (163840) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.leaf ⟨8,11⟩ ⟨100,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨5,10⟩ ⟨112,8⟩ ⟨0,0⟩ 8) (.leaf ⟨5,11⟩ ⟨114,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨5,10⟩ ⟨100,2⟩ ⟨0,0⟩ 5) (.leaf ⟨5,11⟩ ⟨120,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,5⟩ ⟨56,4⟩ ⟨0,0⟩ 3))))
private theorem c_73 : checkTwoVarTree true (507904) (745472) (16384) (8192) (163840) (884736) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (507904) (737280) (16384) (16384) (163840) (884736) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_71 t_74
private theorem c_75 : checkTwoVarTree true (491520) (737280) (32768) (16384) (163840) (884736) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitY3 (.leaf ⟨7,11⟩ ⟨112,-4⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,11⟩ ⟨108,8⟩ ⟨0,0⟩ 6) (.leaf ⟨5,11⟩ ⟨136,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,11⟩ ⟨144,16⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨5,11⟩ ⟨132,16⟩ ⟨0,0⟩ 5)) (.leaf ⟨5,11⟩ ⟨128,16⟩ ⟨0,0⟩ 5))))
private theorem c_76 : checkTwoVarTree true (475136) (761856) (16384) (8192) (163840) (884736) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨5,11⟩ ⟨144,16⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨5,11⟩ ⟨144,16⟩ ⟨0,0⟩ 3) (.leaf ⟨7,12⟩ ⟨160,0⟩ ⟨0,0⟩ 2))))
private theorem c_77 : checkTwoVarTree true (475136) (778240) (16384) (8192) (163840) (884736) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (475136) (770048) (16384) (16384) (163840) (884736) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨112,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨8,11⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨136,-8⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨2,3⟩ ⟨30,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨39,0⟩ ⟨0,0⟩ 3)))
private theorem c_79 : checkTwoVarTree true (507904) (770048) (16384) (16384) (163840) (884736) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (491520) (770048) (32768) (16384) (163840) (884736) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY2 t_75 t_80
private theorem c_81 : checkTwoVarTree true (491520) (753664) (32768) (32768) (163840) (884736) (32768) (32768) t_81 = true := combine_splitY2 (by decide) c_75 c_80
private def t_82 : TwoVarTree := .splitX2 t_70 t_81
private theorem c_82 : checkTwoVarTree true (458752) (753664) (65536) (32768) (163840) (884736) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_70 c_81
private def t_83 : TwoVarTree := .splitY2 t_63 t_82
private theorem c_83 : checkTwoVarTree true (458752) (720896) (65536) (65536) (163840) (884736) (32768) (32768) t_83 = true := combine_splitY2 (by decide) c_63 c_82
private def t_84 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,21⟩ ⟨144,16⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨11,20⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨12,21⟩ ⟨144,8⟩ ⟨0,0⟩ 3))))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-128⟩ 2) (.leaf ⟨11,94⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) .skip)) .skip))
private theorem c_84 : checkTwoVarTree true (458752) (688128) (65536) (32768) (229376) (884736) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-10,-63⟩ 2) (.leaf ⟨4,33⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨3,41⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨2,21⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.leaf ⟨7,11⟩ ⟨104,-8⟩ ⟨0,0⟩ 3)))
private theorem c_85 : checkTwoVarTree true (425984) (753664) (32768) (32768) (212992) (860160) (16384) (8192) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,41⟩ ⟨31,7⟩ ⟨138,-4⟩ 5) .skip) (.leaf ⟨3,42⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.splitX2 .skip (.leaf ⟨5,11⟩ ⟨108,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,12⟩ ⟨120,0⟩ ⟨15,-4⟩ 4))))
private theorem c_86 : checkTwoVarTree true (425984) (753664) (32768) (32768) (212992) (876544) (16384) (8192) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (425984) (753664) (32768) (32768) (212992) (868352) (16384) (16384) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-13,-127⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨3,24⟩ ⟨0,0⟩ ⟨116,-8⟩ 6) (.leaf ⟨1,6⟩ ⟨0,0⟩ ⟨34,-2⟩ 5)) (.splitX3 (.leaf ⟨7,42⟩ ⟨139,37⟩ ⟨144,0⟩ 5) (.leaf ⟨7,11⟩ ⟨108,-4⟩ ⟨0,0⟩ 4)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨3,21⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY3 (.leaf ⟨1,6⟩ ⟨0,0⟩ ⟨30,-1⟩ 4) (.leaf ⟨1,6⟩ ⟨0,0⟩ ⟨29,-2⟩ 4))))))
private theorem c_88 : checkTwoVarTree true (425984) (753664) (32768) (32768) (245760) (868352) (16384) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (425984) (753664) (32768) (32768) (229376) (868352) (32768) (16384) t_89 = true := combine_splitX3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,11⟩ ⟨110,8⟩ ⟨17,-4⟩ 4))))) .skip) .skip)
private theorem c_90 : checkTwoVarTree true (425984) (753664) (32768) (32768) (229376) (901120) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (425984) (753664) (32768) (32768) (229376) (884736) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨10,21⟩ ⟨104,0⟩ ⟨17,-5⟩ 4) .skip) (.leaf ⟨10,21⟩ ⟨160,16⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨5,64⟩ ⟨23,8⟩ ⟨132,0⟩ 7) .skip) .skip)) (.splitX3 (.splitX2 (.leaf ⟨9,22⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,11⟩ ⟨80,4⟩ ⟨10,-3⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨5,11⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨5,11⟩ ⟨96,8⟩ ⟨2,0⟩ 3)) (.leaf ⟨5,11⟩ ⟨92,8⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_92 : checkTwoVarTree true (475136) (737280) (16384) (16384) (229376) (884736) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨12,21⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨11,21⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨92,-4⟩ ⟨0,0⟩ 2))) .skip) (.splitY3 (.splitX3 (.leaf ⟨8,13⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leaf ⟨8,11⟩ ⟨96,-8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨5,10⟩ ⟨110,16⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,5⟩ ⟨52,0⟩ ⟨0,0⟩ 4)) (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,11⟩ ⟨112,8⟩ ⟨0,0⟩ 3))))))
private theorem c_93 : checkTwoVarTree true (507904) (737280) (16384) (16384) (229376) (884736) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (491520) (737280) (32768) (16384) (229376) (884736) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨7,11⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,11⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨7,11⟩ ⟨124,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,11⟩ ⟨130,0⟩ ⟨0,0⟩ 3))) .skip))
private theorem c_95 : checkTwoVarTree true (475136) (761856) (16384) (8192) (229376) (884736) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.leaf ⟨7,12⟩ ⟨120,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨136,16⟩ ⟨0,0⟩ 4) (.leaf ⟨7,12⟩ ⟨136,0⟩ ⟨15,-5⟩ 7)) (.splitX2 (.splitY3 (.leaf ⟨7,12⟩ ⟨104,0⟩ ⟨33,-9⟩ 4) .skip) (.leaf ⟨7,11⟩ ⟨140,0⟩ ⟨0,0⟩ 3))))
private theorem c_96 : checkTwoVarTree true (475136) (778240) (16384) (8192) (229376) (884736) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (475136) (770048) (16384) (16384) (229376) (884736) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY3 (.leaf ⟨8,11⟩ ⟨104,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨8,11⟩ ⟨136,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨128,-8⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨5,11⟩ ⟨116,16⟩ ⟨0,0⟩ 4) (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_98 : checkTwoVarTree true (507904) (761856) (16384) (8192) (229376) (884736) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.leaf ⟨2,3⟩ ⟨29,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨8,11⟩ ⟨140,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨8,13⟩ ⟨136,0⟩ ⟨15,-5⟩ 3) (.leaf ⟨9,13⟩ ⟨136,0⟩ ⟨15,-5⟩ 2))))
private theorem c_99 : checkTwoVarTree true (507904) (778240) (16384) (8192) (229376) (884736) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (507904) (770048) (16384) (16384) (229376) (884736) (32768) (32768) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (491520) (770048) (32768) (16384) (229376) (884736) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := .splitY2 t_94 t_101
private theorem c_102 : checkTwoVarTree true (491520) (753664) (32768) (32768) (229376) (884736) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_94 c_101
private def t_103 : TwoVarTree := .splitX2 t_91 t_102
private theorem c_103 : checkTwoVarTree true (458752) (753664) (65536) (32768) (229376) (884736) (32768) (32768) t_103 = true := combine_splitX2 (by decide) c_91 c_102
private def t_104 : TwoVarTree := .splitY2 t_84 t_103
private theorem c_104 : checkTwoVarTree true (458752) (720896) (65536) (65536) (229376) (884736) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_84 c_103
private def t_105 : TwoVarTree := .splitX3 t_83 t_104
private theorem c_105 : checkTwoVarTree true (458752) (720896) (65536) (65536) (196608) (884736) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_83 c_104
private def t_106 : TwoVarTree := .splitY3 t_62 t_105
private theorem c_106 : checkTwoVarTree true (458752) (720896) (65536) (65536) (196608) (851968) (65536) (65536) t_106 = true := combine_splitY3 (by decide) c_62 c_105
private def t_107 : TwoVarTree := .splitX2 t_51 t_106
private theorem c_107 : checkTwoVarTree true (393216) (720896) (131072) (65536) (196608) (851968) (65536) (65536) t_107 = true := combine_splitX2 (by decide) c_51 c_106
private def t_108 : TwoVarTree := .splitY2 t_48 t_107
private theorem c_108 : checkTwoVarTree true (393216) (655360) (131072) (131072) (196608) (851968) (65536) (65536) t_108 = true := combine_splitY2 (by decide) c_48 c_107
private def t_109 : TwoVarTree := .splitX3 t_47 t_108
private theorem c_109 : checkTwoVarTree true (393216) (655360) (131072) (131072) (131072) (851968) (131072) (65536) t_109 = true := combine_splitX3 (by decide) c_47 c_108
private def t_110 : TwoVarTree := .splitX2 t_0 t_109
private theorem c_110 : checkTwoVarTree true (262144) (655360) (262144) (131072) (131072) (851968) (131072) (65536) t_110 = true := combine_splitX2 (by decide) c_0 c_109

def s3_tree_329 : TwoVarTree := t_110
theorem s3_cert_329 : checkTwoVarTree true (262144) (655360) (262144) (131072) (131072) (851968) (131072) (65536) s3_tree_329 = true := c_110

end DualSmale
