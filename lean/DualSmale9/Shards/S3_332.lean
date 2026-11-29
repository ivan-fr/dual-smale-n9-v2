import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (327680) (819200) (65536) (32768) (163840) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨88,0⟩ ⟨6,-125⟩ ⟨-16,-143⟩ 5) (.splitX2 (.leafQ3 2) (.leafQ3 4)))) (.splitY3 (.leaf ⟨128,0⟩ ⟨7,-128⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 .skip (.leaf ⟨1,24⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leafQ3 3))))
private theorem c_1 : checkTwoVarTree true (294912) (819200) (32768) (32768) (163840) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨11,46⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨5,20⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,6⟩ ⟨48,-8⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2))))
private theorem c_2 : checkTwoVarTree true (360448) (819200) (32768) (32768) (163840) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (327680) (819200) (65536) (32768) (163840) (835584) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (327680) (819200) (65536) (32768) (163840) (819200) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨4,13⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨160,-16⟩ ⟨0,0⟩ 2)) (.leaf ⟨2,7⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨5,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,10⟩ ⟨200,-4⟩ ⟨0,0⟩ 2)))
private theorem c_5 : checkTwoVarTree true (327680) (884736) (65536) (32768) (163840) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (327680) (851968) (65536) (65536) (163840) (819200) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨64,0⟩ ⟨5,-64⟩ ⟨0,0⟩ 3))) (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 7)) (.splitX2 (.splitY2 (.leaf ⟨4,15⟩ ⟨128,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨2,7⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,14⟩ ⟨152,0⟩ ⟨0,0⟩ 2)))
private theorem c_7 : checkTwoVarTree true (327680) (851968) (65536) (65536) (229376) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.splitY2 (.leafQ3 5) (.leafQ3 2))) (.splitY3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_8 : checkTwoVarTree true (294912) (819200) (32768) (32768) (229376) (835584) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 2) (.leaf ⟨5,13⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨3,9⟩ ⟨76,0⟩ ⟨0,0⟩ 2)) (.leafQ3 3)))
private theorem c_9 : checkTwoVarTree true (360448) (819200) (32768) (32768) (212992) (835584) (16384) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 4)) (.splitY2 (.leafQ3 5) (.leafQ3 3)))
private theorem c_10 : checkTwoVarTree true (360448) (819200) (32768) (32768) (245760) (835584) (16384) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (360448) (819200) (32768) (32768) (229376) (835584) (32768) (16384) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX2 t_8 t_11
private theorem c_12 : checkTwoVarTree true (327680) (819200) (65536) (32768) (229376) (835584) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_8 c_11
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨4,13⟩ ⟨160,-8⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨4,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leafQ3 2))) (.leaf ⟨2,7⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨5,13⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_13 : checkTwoVarTree true (327680) (884736) (65536) (32768) (229376) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (327680) (851968) (65536) (65536) (229376) (835584) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (327680) (851968) (65536) (65536) (229376) (819200) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := .splitX3 t_6 t_15
private theorem c_16 : checkTwoVarTree true (327680) (851968) (65536) (65536) (196608) (819200) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_6 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨3,6⟩ ⟨50,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨7,12⟩ ⟨96,-8⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨13,23⟩ ⟨128,-16⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY3 (.leaf ⟨13,25⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨3,6⟩ ⟨52,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨3,6⟩ ⟨44,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leafQ3 5) (.leaf ⟨7,12⟩ ⟨112,-4⟩ ⟨0,0⟩ 2))))))
private theorem c_17 : checkTwoVarTree true (425984) (802816) (32768) (16384) (196608) (819200) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,12⟩ ⟨120,-8⟩ ⟨0,0⟩ 2)))
private theorem c_18 : checkTwoVarTree true (425984) (835584) (32768) (16384) (196608) (819200) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (425984) (819200) (32768) (32768) (196608) (819200) (65536) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨7,12⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨7,12⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨23,0⟩ ⟨0,0⟩ 1))) (.splitX3 (.leaf ⟨7,12⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨7,12⟩ ⟨112,0⟩ ⟨0,0⟩ 2)))
private theorem c_20 : checkTwoVarTree true (491520) (819200) (32768) (32768) (196608) (819200) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (458752) (819200) (65536) (32768) (196608) (819200) (65536) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨6,13⟩ ⟨160,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,12⟩ ⟨184,-8⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_22 : checkTwoVarTree true (458752) (884736) (65536) (32768) (196608) (819200) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (458752) (851968) (65536) (65536) (196608) (819200) (65536) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_16 t_23
private theorem c_24 : checkTwoVarTree true (393216) (851968) (131072) (65536) (196608) (819200) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_16 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨-1,23⟩ ⟨0,0⟩ ⟨120,-2⟩ 5) (.leaf ⟨0,3⟩ ⟨0,0⟩ ⟨19,0⟩ 4))) (.splitX2 (.leafQ3 3) (.leafQ3 6))) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,12⟩ ⟨0,0⟩ ⟨64,-8⟩ 3) .skip) (.leaf ⟨0,12⟩ ⟨0,0⟩ ⟨72,-1⟩ 5))) (.splitX2 (.leafQ3 3) (.leaf ⟨0,1⟩ ⟨17,4⟩ ⟨0,0⟩ 4))))
private theorem c_25 : checkTwoVarTree true (294912) (819200) (32768) (32768) (147456) (868352) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,24⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 4)))
private theorem c_26 : checkTwoVarTree true (294912) (819200) (32768) (32768) (180224) (868352) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (294912) (819200) (32768) (32768) (163840) (868352) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨4,11⟩ ⟨128,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨3,6⟩ ⟨64,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨5,13⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.leaf ⟨6,13⟩ ⟨160,-16⟩ ⟨0,0⟩ 2)))
private theorem c_28 : checkTwoVarTree true (360448) (819200) (32768) (32768) (147456) (860160) (16384) (8192) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,21⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY3 (.leaf ⟨1,24⟩ ⟨0,0⟩ ⟨120,-16⟩ 3) (.leaf ⟨0,6⟩ ⟨0,0⟩ ⟨29,-4⟩ 4))) (.splitY2 (.leaf ⟨4,11⟩ ⟨136,0⟩ ⟨0,0⟩ 4) (.leaf ⟨3,6⟩ ⟨80,-8⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨0,2⟩ ⟨32,9⟩ ⟨0,0⟩ 2) (.leaf ⟨6,11⟩ ⟨184,-16⟩ ⟨0,0⟩ 2)))
private theorem c_29 : checkTwoVarTree true (360448) (819200) (32768) (32768) (147456) (876544) (16384) (8192) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (360448) (819200) (32768) (32768) (147456) (868352) (16384) (16384) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,12⟩ ⟨37,7⟩ ⟨64,0⟩ 5) (.leafQ3 5)) (.leaf ⟨3,6⟩ ⟨64,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 3) (.leaf ⟨6,13⟩ ⟨160,-8⟩ ⟨0,0⟩ 2)))
private theorem c_31 : checkTwoVarTree true (360448) (819200) (32768) (32768) (180224) (860160) (16384) (8192) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,24⟩ ⟨0,0⟩ ⟨136,-8⟩ 7) (.leaf ⟨1,12⟩ ⟨0,0⟩ ⟨80,-8⟩ 5)) (.splitX3 (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨3,24⟩ ⟨107,22⟩ ⟨128,0⟩ 3) (.leaf ⟨1,12⟩ ⟨22,4⟩ ⟨64,-4⟩ 4)))) (.splitX2 (.leafQ3 4) (.leaf ⟨6,11⟩ ⟨184,-16⟩ ⟨0,0⟩ 2)))
private theorem c_32 : checkTwoVarTree true (360448) (819200) (32768) (32768) (180224) (876544) (16384) (8192) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (360448) (819200) (32768) (32768) (180224) (868352) (16384) (16384) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitX3 t_30 t_33
private theorem c_34 : checkTwoVarTree true (360448) (819200) (32768) (32768) (163840) (868352) (32768) (16384) t_34 = true := combine_splitX3 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX2 t_27 t_34
private theorem c_35 : checkTwoVarTree true (327680) (819200) (65536) (32768) (163840) (868352) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_27 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX3 (.leaf ⟨4,9⟩ ⟨200,-28⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨5,11⟩ ⟨184,0⟩ ⟨0,0⟩ 2) (.leafQ3 4))) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 2)))
private theorem c_36 : checkTwoVarTree true (327680) (884736) (65536) (32768) (163840) (868352) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree true (327680) (851968) (65536) (65536) (163840) (868352) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 4) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 5) .skip)))) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip))
private theorem c_38 : checkTwoVarTree true (294912) (819200) (32768) (32768) (163840) (901120) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-1,42⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨176,16⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨64,6⟩ ⟨0,0⟩ 2) (.leaf ⟨0,2⟩ ⟨128,2⟩ ⟨19,-4⟩ 5)) (.leaf ⟨2,8⟩ ⟨128,12⟩ ⟨23,-3⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨13,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨15,-4⟩ 3))))
private theorem c_39 : checkTwoVarTree true (360448) (819200) (32768) (32768) (147456) (892928) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .skip
private theorem c_40 : checkTwoVarTree true (360448) (802816) (32768) (16384) (147456) (909312) (16384) (8192) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 4)) (.splitY2 .skip (.leafQ3 5))) (.splitY3 (.leafQ3 5) (.leaf ⟨0,6⟩ ⟨0,0⟩ ⟨52,1⟩ 4)))
private theorem c_41 : checkTwoVarTree true (344064) (835584) (16384) (16384) (147456) (909312) (16384) (8192) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4) (.splitY2 (.leaf ⟨2,13⟩ ⟨184,26⟩ ⟨39,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-8⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-8⟩ 6) (.splitY2 (.leaf ⟨2,13⟩ ⟨176,32⟩ ⟨47,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-8⟩ 2))))
private theorem c_42 : checkTwoVarTree true (376832) (835584) (16384) (16384) (147456) (909312) (16384) (8192) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (360448) (835584) (32768) (16384) (147456) (909312) (16384) (8192) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitY2 t_40 t_43
private theorem c_44 : checkTwoVarTree true (360448) (819200) (32768) (32768) (147456) (909312) (16384) (8192) t_44 = true := combine_splitY2 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitY3 t_39 t_44
private theorem c_45 : checkTwoVarTree true (360448) (819200) (32768) (32768) (147456) (901120) (16384) (16384) t_45 = true := combine_splitY3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,12⟩ ⟨0,0⟩ ⟨56,-8⟩ 5) (.leaf ⟨1,24⟩ ⟨4,0⟩ ⟨112,-8⟩ 7)) (.splitY3 (.leaf ⟨1,12⟩ ⟨7,2⟩ ⟨68,0⟩ 4) .skip))) (.splitX2 (.leafQ3 7) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4) (.leafQ3 3))))
private theorem c_46 : checkTwoVarTree true (360448) (819200) (32768) (32768) (180224) (892928) (16384) (8192) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨31,-7⟩ 6) (.splitY2 .skip (.leafQ3 3))) (.leafQ3 4))))
private theorem c_47 : checkTwoVarTree true (360448) (819200) (32768) (32768) (180224) (909312) (16384) (8192) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (360448) (819200) (32768) (32768) (180224) (901120) (16384) (16384) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (360448) (819200) (32768) (32768) (163840) (901120) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitX2 t_38 t_49
private theorem c_50 : checkTwoVarTree true (327680) (819200) (65536) (32768) (163840) (901120) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_38 c_49
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 5)) (.leafQ3 5))
private theorem c_51 : checkTwoVarTree true (294912) (884736) (32768) (32768) (163840) (901120) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨7,-3⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 8) (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 2)) (.leafQ3 8)))
private theorem c_52 : checkTwoVarTree true (360448) (884736) (32768) (32768) (147456) (901120) (16384) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 2)))
private theorem c_53 : checkTwoVarTree true (360448) (884736) (32768) (32768) (180224) (901120) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (360448) (884736) (32768) (32768) (163840) (901120) (32768) (16384) t_54 = true := combine_splitX3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitX2 t_51 t_54
private theorem c_55 : checkTwoVarTree true (327680) (884736) (65536) (32768) (163840) (901120) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_51 c_54
private def t_56 : TwoVarTree := .splitY2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (327680) (851968) (65536) (65536) (163840) (901120) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := .splitY3 t_37 t_56
private theorem c_57 : checkTwoVarTree true (327680) (851968) (65536) (65536) (163840) (884736) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_37 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) (.leafQ3 2)) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 5)))
private theorem c_58 : checkTwoVarTree true (294912) (819200) (32768) (32768) (229376) (868352) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) (.leaf ⟨3,6⟩ ⟨60,-4⟩ ⟨8,-2⟩ 5)) (.leafQ3 4)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨3,24⟩ ⟨83,18⟩ ⟨136,0⟩ 7) (.leafQ3 4))) (.leafQ3 5)))
private theorem c_59 : checkTwoVarTree true (360448) (819200) (32768) (32768) (212992) (868352) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 2)) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.leafQ3 3)))
private theorem c_60 : checkTwoVarTree true (360448) (819200) (32768) (32768) (245760) (868352) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (360448) (819200) (32768) (32768) (229376) (868352) (32768) (16384) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitX2 t_58 t_61
private theorem c_62 : checkTwoVarTree true (327680) (819200) (65536) (32768) (229376) (868352) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_58 c_61
private def t_63 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_63 : checkTwoVarTree true (294912) (884736) (32768) (32768) (229376) (868352) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨3,7⟩ ⟨136,0⟩ ⟨0,0⟩ 1)) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨5,-2⟩ 2)) (.leafQ3 3)))
private theorem c_64 : checkTwoVarTree true (360448) (884736) (32768) (32768) (229376) (868352) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (327680) (884736) (65536) (32768) (229376) (868352) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitY2 t_62 t_65
private theorem c_66 : checkTwoVarTree true (327680) (851968) (65536) (65536) (229376) (868352) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨3,25⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4)))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3)))))
private theorem c_67 : checkTwoVarTree true (327680) (819200) (65536) (32768) (229376) (901120) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_68 : checkTwoVarTree true (327680) (884736) (65536) (32768) (229376) (901120) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (327680) (851968) (65536) (65536) (229376) (901120) (32768) (16384) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY3 t_66 t_69
private theorem c_70 : checkTwoVarTree true (327680) (851968) (65536) (65536) (229376) (884736) (32768) (32768) t_70 = true := combine_splitY3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX3 t_57 t_70
private theorem c_71 : checkTwoVarTree true (327680) (851968) (65536) (65536) (196608) (884736) (65536) (32768) t_71 = true := combine_splitX3 (by decide) c_57 c_70
private def t_72 : TwoVarTree := (.splitY3 (.leaf ⟨5,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,11⟩ ⟨148,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 .skip (.leaf ⟨3,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨4,11⟩ ⟨160,16⟩ ⟨0,0⟩ 3)))))
private theorem c_72 : checkTwoVarTree true (409600) (794624) (16384) (8192) (163840) (884736) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.leaf ⟨3,6⟩ ⟨76,-4⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨4,11⟩ ⟨184,16⟩ ⟨0,0⟩ 3) (.leaf ⟨7,12⟩ ⟨192,-8⟩ ⟨14,-5⟩ 3)) (.splitY3 (.leaf ⟨3,6⟩ ⟨80,0⟩ ⟨17,-5⟩ 4) (.splitX3 (.leaf ⟨3,6⟩ ⟨64,-4⟩ ⟨16,-5⟩ 5) (.leaf ⟨0,6⟩ ⟨26,9⟩ ⟨24,1⟩ 5)))))
private theorem c_73 : checkTwoVarTree true (409600) (811008) (16384) (8192) (163840) (884736) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (409600) (802816) (16384) (16384) (163840) (884736) (32768) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨4,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨4,11⟩ ⟨160,24⟩ ⟨0,0⟩ 4) (.leaf ⟨7,12⟩ ⟨160,0⟩ ⟨14,-5⟩ 4)))) (.splitY3 (.leaf ⟨7,12⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨7,12⟩ ⟨192,-16⟩ ⟨14,-6⟩ 3) (.leaf ⟨5,13⟩ ⟨176,16⟩ ⟨23,-5⟩ 6))))
private theorem c_75 : checkTwoVarTree true (442368) (802816) (16384) (16384) (163840) (884736) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (425984) (802816) (32768) (16384) (163840) (884736) (32768) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.leaf ⟨6,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY2 (.leaf ⟨5,9⟩ ⟨192,0⟩ ⟨15,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2)) (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4)))))
private theorem c_77 : checkTwoVarTree true (409600) (835584) (16384) (16384) (163840) (884736) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨7,-3⟩ 3))
private theorem c_78 : checkTwoVarTree true (442368) (835584) (16384) (16384) (163840) (884736) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (425984) (835584) (32768) (16384) (163840) (884736) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY2 t_76 t_79
private theorem c_80 : checkTwoVarTree true (425984) (819200) (32768) (32768) (163840) (884736) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,12⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,12⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨2,3⟩ ⟨38,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨40,0⟩ ⟨0,0⟩ 2))) (.splitX2 (.leaf ⟨7,13⟩ ⟨192,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨44,0⟩ ⟨0,0⟩ 2)))
private theorem c_81 : checkTwoVarTree true (491520) (819200) (32768) (32768) (163840) (884736) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (458752) (819200) (65536) (32768) (163840) (884736) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,11⟩ ⟨200,-16⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,-28⟩ ⟨3,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-2⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-16⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨208,-16⟩ ⟨1,-1⟩ 2)))
private theorem c_83 : checkTwoVarTree true (458752) (884736) (65536) (32768) (163840) (884736) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY2 t_82 t_83
private theorem c_84 : checkTwoVarTree true (458752) (851968) (65536) (65536) (163840) (884736) (32768) (32768) t_84 = true := combine_splitY2 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,12⟩ ⟨128,-8⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,13⟩ ⟨160,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,6⟩ ⟨72,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨1,12⟩ ⟨54,18⟩ ⟨68,8⟩ 4)) (.leaf ⟨7,12⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨6,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨0,0⟩ 1))))
private theorem c_85 : checkTwoVarTree true (425984) (819200) (32768) (32768) (212992) (868352) (16384) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4)) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leaf ⟨7,12⟩ ⟨144,0⟩ ⟨0,0⟩ 3)) (.leafQ3 7)))
private theorem c_86 : checkTwoVarTree true (425984) (819200) (32768) (32768) (245760) (868352) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (425984) (819200) (32768) (32768) (229376) (868352) (32768) (16384) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,12⟩ ⟨144,0⟩ ⟨0,0⟩ 5))
private theorem c_88 : checkTwoVarTree true (491520) (819200) (32768) (32768) (229376) (868352) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (458752) (819200) (65536) (32768) (229376) (868352) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨6,13⟩ ⟨200,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,13⟩ ⟨184,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2)) (.leaf ⟨7,13⟩ ⟨200,0⟩ ⟨0,0⟩ 2))
private theorem c_90 : checkTwoVarTree true (458752) (884736) (65536) (32768) (229376) (868352) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (458752) (851968) (65536) (65536) (229376) (868352) (32768) (16384) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,6⟩ ⟨32,0⟩ ⟨33,-9⟩ 4) (.leaf ⟨1,24⟩ ⟨31,7⟩ ⟨128,0⟩ 6)) (.leaf ⟨1,12⟩ ⟨0,0⟩ ⟨64,0⟩ 7)) (.splitX3 (.leaf ⟨7,12⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨31,-9⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-3⟩ 3) (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨7,-2⟩ 2)))
private theorem c_92 : checkTwoVarTree true (425984) (819200) (32768) (32768) (212992) (892928) (16384) (8192) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨3,6⟩ ⟨44,0⟩ ⟨32,-9⟩ 3)) .skip) .skip) (.splitX3 (.splitY2 (.leaf ⟨7,12⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-4⟩ 4)) (.splitY3 (.splitY2 .skip (.leaf ⟨7,14⟩ ⟨120,8⟩ ⟨79,-15⟩ 2)) (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨15,-4⟩ 4))))) (.splitX2 (.splitX3 (.leaf ⟨7,14⟩ ⟨176,8⟩ ⟨72,-13⟩ 3) (.leafQ3 3)) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨15,-4⟩ 3)))
private theorem c_93 : checkTwoVarTree true (425984) (819200) (32768) (32768) (212992) (909312) (16384) (8192) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (425984) (819200) (32768) (32768) (212992) (901120) (16384) (16384) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 3)) (.splitX3 (.leaf ⟨7,12⟩ ⟨96,0⟩ ⟨62,-16⟩ 6) (.leaf ⟨7,20⟩ ⟨80,8⟩ ⟨153,-19⟩ 6))) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_95 : checkTwoVarTree true (425984) (819200) (32768) (32768) (245760) (892928) (16384) (8192) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨7,12⟩ ⟨88,0⟩ ⟨70,-17⟩ 6) (.leaf ⟨3,25⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨1,6⟩ ⟨0,0⟩ ⟨48,0⟩ 4) .skip))) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_96 : checkTwoVarTree true (425984) (819200) (32768) (32768) (245760) (909312) (16384) (8192) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (425984) (819200) (32768) (32768) (245760) (901120) (16384) (16384) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_94 t_97
private theorem c_98 : checkTwoVarTree true (425984) (819200) (32768) (32768) (229376) (901120) (32768) (16384) t_98 = true := combine_splitX3 (by decide) c_94 c_97
private def t_99 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨7,12⟩ ⟨160,0⟩ ⟨0,0⟩ 3) (.leaf ⟨7,12⟩ ⟨164,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨7,12⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨8,13⟩ ⟨144,0⟩ ⟨31,-9⟩ 4) (.splitY3 (.leaf ⟨7,12⟩ ⟨70,2⟩ ⟨77,-18⟩ 3) (.leaf ⟨7,14⟩ ⟨100,8⟩ ⟨87,-15⟩ 4))))) (.splitY2 (.leaf ⟨2,3⟩ ⟨37,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨2,3⟩ ⟨40,0⟩ ⟨0,0⟩ 2)))
private theorem c_99 : checkTwoVarTree true (491520) (802816) (32768) (16384) (229376) (901120) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,12⟩ ⟨176,-4⟩ ⟨7,-3⟩ 2) (.leaf ⟨2,3⟩ ⟨40,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨7,12⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨176,-4⟩ ⟨11,-4⟩ 2) (.leaf ⟨8,12⟩ ⟨160,-8⟩ ⟨7,-3⟩ 2))))
private theorem c_100 : checkTwoVarTree true (491520) (835584) (32768) (16384) (229376) (901120) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (491520) (819200) (32768) (32768) (229376) (901120) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitX2 t_98 t_101
private theorem c_102 : checkTwoVarTree true (458752) (819200) (65536) (32768) (229376) (901120) (32768) (16384) t_102 = true := combine_splitX2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨7,-3⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_103 : checkTwoVarTree true (425984) (884736) (32768) (32768) (229376) (901120) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨3,-2⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2)) (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨3,-2⟩ 2))
private theorem c_104 : checkTwoVarTree true (491520) (884736) (32768) (32768) (229376) (901120) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (458752) (884736) (65536) (32768) (229376) (901120) (32768) (16384) t_105 = true := combine_splitX2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := .splitY2 t_102 t_105
private theorem c_106 : checkTwoVarTree true (458752) (851968) (65536) (65536) (229376) (901120) (32768) (16384) t_106 = true := combine_splitY2 (by decide) c_102 c_105
private def t_107 : TwoVarTree := .splitY3 t_91 t_106
private theorem c_107 : checkTwoVarTree true (458752) (851968) (65536) (65536) (229376) (884736) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_91 c_106
private def t_108 : TwoVarTree := .splitX3 t_84 t_107
private theorem c_108 : checkTwoVarTree true (458752) (851968) (65536) (65536) (196608) (884736) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_84 c_107
private def t_109 : TwoVarTree := .splitX2 t_71 t_108
private theorem c_109 : checkTwoVarTree true (393216) (851968) (131072) (65536) (196608) (884736) (65536) (32768) t_109 = true := combine_splitX2 (by decide) c_71 c_108
private def t_110 : TwoVarTree := .splitY3 t_24 t_109
private theorem c_110 : checkTwoVarTree true (393216) (851968) (131072) (65536) (196608) (851968) (65536) (65536) t_110 = true := combine_splitY3 (by decide) c_24 c_109

def s3_tree_332 : TwoVarTree := t_110
theorem s3_cert_332 : checkTwoVarTree true (393216) (851968) (131072) (65536) (196608) (851968) (65536) (65536) s3_tree_332 = true := c_110

end DualSmale
