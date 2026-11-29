import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_0 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (425984) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨46,-32⟩ ⟨0,1⟩ 3) (.leaf ⟨-1,0⟩ ⟨44,-28⟩ ⟨0,1⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,1⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (425984) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,-2⟩ ⟨130,74⟩ ⟨-3,2⟩ 2) (.leaf ⟨-1,0⟩ ⟨64,-1⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨-1,-2⟩ ⟨126,74⟩ ⟨-3,2⟩ 2) (.leaf ⟨-1,0⟩ ⟨64,-1⟩ ⟨0,0⟩ 5))) (.splitX3 (.leaf ⟨68,4⟩ ⟨0,0⟩ ⟨7,-63⟩ 3) (.leaf ⟨24,119⟩ ⟨0,0⟩ ⟨128,-8⟩ 7)))
private theorem c_2 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (425984) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (425984) (835584) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX3 (.leaf ⟨112,2⟩ ⟨0,0⟩ ⟨10,-99⟩ 4) (.splitY3 (.leaf ⟨30,63⟩ ⟨0,0⟩ ⟨64,-20⟩ 2) (.leaf ⟨58,4⟩ ⟨0,0⟩ ⟨13,-63⟩ 3)))
private theorem c_4 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (425984) (835584) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (425984) (835584) (32768) (16384) t_5 = true := combine_splitX2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-127⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 6)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-125⟩ 6) (.leaf ⟨17,127⟩ ⟨0,0⟩ ⟨128,0⟩ 7)))
private theorem c_6 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (425984) (835584) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (425984) (835584) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_0 t_7
private theorem c_8 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (425984) (819200) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_0 c_7
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨40,-42⟩ ⟨0,1⟩ 3) (.leaf ⟨-1,-2⟩ ⟨114,58⟩ ⟨-2,2⟩ 4)) (.splitX3 (.leaf ⟨100,2⟩ ⟨0,0⟩ ⟨19,-81⟩ 3) (.leaf ⟨43,124⟩ ⟨0,0⟩ ⟨128,-12⟩ 5))) (.splitX2 (.splitY2 (.leaf ⟨-1,-2⟩ ⟨106,58⟩ ⟨-2,2⟩ 3) (.leaf ⟨-1,-2⟩ ⟨106,58⟩ ⟨-2,2⟩ 4)) (.splitX3 (.leaf ⟨112,-2⟩ ⟨0,0⟩ ⟨19,-97⟩ 3) (.leaf ⟨29,121⟩ ⟨0,0⟩ ⟨128,2⟩ 8))))
private theorem c_9 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (491520) (802816) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.leaf ⟨100,0⟩ ⟨0,0⟩ ⟨20,-81⟩ 4) (.splitY3 (.leaf ⟨3,70⟩ ⟨0,0⟩ ⟨64,16⟩ 3) (.leaf ⟨21,118⟩ ⟨0,0⟩ ⟨128,8⟩ 3)))
private theorem c_10 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (491520) (802816) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (491520) (802816) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,-2⟩ ⟨102,62⟩ ⟨-2,2⟩ 3) (.splitX3 (.leaf ⟨-1,0⟩ ⟨63,-1⟩ ⟨0,1⟩ 2) (.leaf ⟨-1,0⟩ ⟨63,-1⟩ ⟨0,0⟩ 4))) (.splitX3 (.leaf ⟨13,138⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨25,126⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-122⟩ 5) (.leaf ⟨23,126⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_12 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (491520) (802816) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.leaf ⟨134,2⟩ ⟨0,0⟩ ⟨30,-123⟩ 6) (.splitY3 (.leaf ⟨33,117⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨19,61⟩ ⟨0,0⟩ ⟨76,-8⟩ 3)))
private theorem c_13 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (491520) (802816) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (491520) (802816) (32768) (16384) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY2 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (491520) (802816) (32768) (16384) t_15 = true := combine_splitY2 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨112,10⟩ ⟨0,0⟩ ⟨28,-125⟩ 3) (.leaf ⟨15,108⟩ ⟨0,0⟩ ⟨144,2⟩ 4)) (.splitY3 (.leaf ⟨28,-6⟩ ⟨0,0⟩ ⟨-3,-36⟩ 4) (.leaf ⟨5,90⟩ ⟨0,0⟩ ⟨128,0⟩ 6))) (.splitX3 (.splitY3 (.leaf ⟨1,14⟩ ⟨0,0⟩ ⟨16,0⟩ 3) (.leaf ⟨112,20⟩ ⟨0,0⟩ ⟨45,-141⟩ 4)) (.splitY3 (.leaf ⟨120,-30⟩ ⟨0,0⟩ ⟨-19,-152⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,-128⟩ 4))))
private theorem c_16 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (491520) (835584) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨28,-141⟩ 3) (.leaf ⟨4,89⟩ ⟨0,0⟩ ⟨128,6⟩ 4)) (.splitY3 (.leaf ⟨17,88⟩ ⟨0,0⟩ ⟨128,-8⟩ 4) (.leaf ⟨5,92⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨64,18⟩ ⟨0,0⟩ ⟨31,-78⟩ 3) (.leaf ⟨0,45⟩ ⟨0,0⟩ ⟨64,4⟩ 4)) (.splitY3 (.leaf ⟨21,88⟩ ⟨0,0⟩ ⟨128,-8⟩ 5) (.leaf ⟨7,92⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_17 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (491520) (835584) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (491520) (835584) (32768) (16384) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_15 t_18
private theorem c_19 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (491520) (819200) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := .splitX3 t_8 t_19
private theorem c_20 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (458752) (819200) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_8 c_19
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 7) (.splitY3 (.leaf ⟨3,23⟩ ⟨0,0⟩ ⟨30,-1⟩ 3) (.leaf ⟨1,87⟩ ⟨0,0⟩ ⟨130,0⟩ 6))) (.splitX3 (.leaf ⟨-19,127⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitY3 (.leaf ⟨15,66⟩ ⟨0,0⟩ ⟨86,-8⟩ 4) (.leaf ⟨3,91⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_21 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (425984) (868352) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨104,2⟩ ⟨0,0⟩ ⟨9,-143⟩ 3) (.leaf ⟨1,69⟩ ⟨0,0⟩ ⟨108,4⟩ 4)) (.splitY3 (.leaf ⟨4,45⟩ ⟨0,0⟩ ⟨66,-2⟩ 4) (.leaf ⟨1,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨9,113⟩ ⟨0,0⟩ ⟨152,-8⟩ 3) (.leaf ⟨6,93⟩ ⟨0,0⟩ ⟨144,-2⟩ 5)) (.splitY3 (.leaf ⟨3,45⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨3,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_22 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (425984) (868352) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (425984) (868352) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.leaf ⟨15,94⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leaf ⟨1,10⟩ ⟨1,0⟩ ⟨126,0⟩ 7) (.leaf ⟨5,43⟩ ⟨0,0⟩ ⟨76,0⟩ 8)))
private theorem c_24 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (409600) (892928) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,-2⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨126,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 8)))
private theorem c_25 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (409600) (909312) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (409600) (901120) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.leaf ⟨2,49⟩ ⟨0,1⟩ ⟨204,32⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3)) (.splitX3 (.leaf ⟨0,2⟩ ⟨1,0⟩ ⟨136,4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,0⟩ 3))))
private theorem c_27 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (442368) (892928) (16384) (8192) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨150,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_28 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (442368) (909312) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (442368) (901120) (16384) (16384) t_29 = true := combine_splitY3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitX3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (425984) (901120) (32768) (16384) t_30 = true := combine_splitX3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨8,47⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨-1,94⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,16⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨172,-10⟩ 3)) .skip)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))))
private theorem c_31 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (425984) (901120) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (425984) (901120) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨9,62⟩ ⟨0,0⟩ ⟨104,-20⟩ 4) (.splitX2 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨130,0⟩ 4) (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨144,0⟩ 4))) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 8)))
private theorem c_33 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (409600) (901120) (16384) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨138,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨1,2⟩ ⟨1,0⟩ ⟨136,2⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 8))
private theorem c_34 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (442368) (901120) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (425984) (901120) (32768) (16384) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)))
private theorem c_36 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (425984) (901120) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitX2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (425984) (901120) (32768) (16384) t_37 = true := combine_splitX2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := .splitY2 t_32 t_37
private theorem c_38 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (425984) (901120) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_32 c_37
private def t_39 : TwoVarTree := .splitY3 t_23 t_38
private theorem c_39 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (425984) (884736) (32768) (32768) t_39 = true := combine_splitY3 (by decide) c_23 c_38
private def t_40 : TwoVarTree := (.splitY3 (.leaf ⟨19,90⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨11,53⟩ ⟨0,1⟩ ⟨204,8⟩ 5))
private theorem c_40 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (475136) (868352) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.leaf ⟨1,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨15,47⟩ ⟨0,1⟩ ⟨210,24⟩ 4))
private theorem c_41 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (507904) (860160) (16384) (8192) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,6⟩ ⟨1,0⟩ ⟨114,-2⟩ 6) (.leaf ⟨2,12⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.splitX3 (.leaf ⟨17,62⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leaf ⟨1,64⟩ ⟨0,0⟩ ⟨132,4⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨3,10⟩ ⟨1,0⟩ ⟨132,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨138,-16⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨152,-14⟩ 4))))
private theorem c_42 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (507904) (876544) (16384) (8192) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (507904) (868352) (16384) (16384) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (491520) (868352) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,91⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨28,69⟩ ⟨0,1⟩ ⟨218,-22⟩ 6)) (.splitY3 (.splitY2 (.leaf ⟨3,93⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨15,78⟩ ⟨0,0⟩ ⟨140,-14⟩ 3) (.leaf ⟨-2,31⟩ ⟨0,0⟩ ⟨56,2⟩ 3)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,0⟩ 4) .skip) .skip))))
private theorem c_45 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (491520) (868352) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (491520) (868352) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨9,56⟩ ⟨0,1⟩ ⟨188,10⟩ 3) (.splitX2 (.leaf ⟨6,48⟩ ⟨0,1⟩ ⟨174,14⟩ 3) (.splitX3 (.leaf ⟨8,11⟩ ⟨1,0⟩ ⟨164,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3)))) (.splitY2 (.leaf ⟨10,43⟩ ⟨0,1⟩ ⟨188,18⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6))))
private theorem c_47 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (475136) (868352) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.leaf ⟨3,56⟩ ⟨0,1⟩ ⟨216,28⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨3,4⟩ ⟨1,0⟩ ⟨132,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨130,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨146,0⟩ 3))))
private theorem c_48 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (507904) (860160) (16384) (8192) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨134,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)))
private theorem c_49 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (507904) (876544) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (507904) (868352) (16384) (16384) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (491520) (868352) (32768) (16384) t_51 = true := combine_splitX3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,64⟩ ⟨0,1⟩ ⟨202,12⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-18,-127⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨146,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨148,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨11,58⟩ ⟨0,1⟩ ⟨210,14⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)))
private theorem c_52 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (475136) (868352) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨146,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨156,0⟩ 5)) .skip) (.splitX2 (.splitX3 (.leaf ⟨4,7⟩ ⟨1,0⟩ ⟨160,0⟩ 3) (.leaf ⟨5,11⟩ ⟨1,0⟩ ⟨162,14⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨4,14⟩ ⟨1,0⟩ ⟨156,16⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨156,12⟩ 4)) .skip) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_53 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (507904) (868352) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (491520) (868352) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (491520) (868352) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitY2 t_46 t_55
private theorem c_56 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (491520) (868352) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_46 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,12⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨2,12⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨122,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨156,-32⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨188,-58⟩ 3))))
private theorem c_57 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (475136) (892928) (16384) (8192) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨144,-16⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨142,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨160,-16⟩ 3))) (.leaf ⟨4,35⟩ ⟨0,1⟩ ⟨218,54⟩ 4))
private theorem c_58 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (475136) (909312) (16384) (8192) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (475136) (901120) (16384) (16384) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,8⟩ ⟨1,0⟩ ⟨124,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨120,0⟩ 7)) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨126,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨132,0⟩ 3)) (.leaf ⟨11,46⟩ ⟨0,1⟩ ⟨218,20⟩ 3)))
private theorem c_60 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (507904) (892928) (16384) (8192) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨124,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨140,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))
private theorem c_61 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (507904) (909312) (16384) (8192) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY3 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (507904) (901120) (16384) (16384) t_62 = true := combine_splitY3 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitX3 t_59 t_62
private theorem c_63 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (491520) (901120) (32768) (16384) t_63 = true := combine_splitX3 (by decide) c_59 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨160,-16⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨158,0⟩ 3) .skip) .skip)) .skip) .skip)
private theorem c_64 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (491520) (901120) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (491520) (901120) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨142,0⟩ 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨136,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 7)) (.splitY3 (.splitY2 (.leaf ⟨10,39⟩ ⟨0,1⟩ ⟨214,20⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)))
private theorem c_66 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (491520) (901120) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))) (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)) .skip))
private theorem c_67 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (491520) (901120) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (491520) (901120) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY2 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (491520) (901120) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitY3 t_56 t_69
private theorem c_70 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (491520) (884736) (32768) (32768) t_70 = true := combine_splitY3 (by decide) c_56 c_69
private def t_71 : TwoVarTree := .splitX3 t_39 t_70
private theorem c_71 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (458752) (884736) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_39 c_70
private def t_72 : TwoVarTree := .splitY3 t_20 t_71
private theorem c_72 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (458752) (851968) (65536) (65536) t_72 = true := combine_splitY3 (by decide) c_20 c_71
private def t_73 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨13,-99⟩ 4) (.splitY3 (.leaf ⟨11,67⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨5,119⟩ ⟨0,0⟩ ⟨128,16⟩ 3))) .skip) (.splitX2 (.splitX3 (.leaf ⟨130,6⟩ ⟨0,0⟩ ⟨19,-126⟩ 6) (.splitY3 (.leaf ⟨13,59⟩ ⟨0,0⟩ ⟨64,-2⟩ 3) (.leaf ⟨24,103⟩ ⟨0,0⟩ ⟨128,-8⟩ 3))) .skip)))
private theorem c_73 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (425984) (819200) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨13,137⟩ ⟨0,0⟩ ⟨112,18⟩ 4) (.splitY3 (.leaf ⟨136,4⟩ ⟨0,0⟩ ⟨38,-121⟩ 3) .skip)) .skip) (.splitX2 (.splitX3 (.leaf ⟨9,141⟩ ⟨0,0⟩ ⟨128,26⟩ 6) (.splitY3 (.leaf ⟨29,120⟩ ⟨0,0⟩ ⟨128,8⟩ 3) (.leaf ⟨19,106⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨112,26⟩ ⟨0,0⟩ ⟨55,-128⟩ 3) (.leaf ⟨11,91⟩ ⟨0,0⟩ ⟨128,-8⟩ 4)) .skip) .skip)))
private theorem c_74 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (491520) (819200) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (458752) (819200) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨112,10⟩ ⟨0,0⟩ ⟨16,-127⟩ 3) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨16,-143⟩ 3) (.leaf ⟨2,93⟩ ⟨0,0⟩ ⟨142,2⟩ 5)) (.splitY3 (.leaf ⟨10,91⟩ ⟨0,0⟩ ⟨128,-6⟩ 4) .skip)) .skip)) .skip) .skip)
private theorem c_76 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (458752) (884736) (65536) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (458752) (851968) (65536) (65536) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .splitX2 t_72 t_77
private theorem c_78 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (458752) (851968) (65536) (65536) t_78 = true := combine_splitX2 (by decide) c_72 c_77

def s3_tree_30 : TwoVarTree := t_78
theorem s3_cert_30 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (458752) (851968) (65536) (65536) s3_tree_30 = true := c_78

end DualSmale
