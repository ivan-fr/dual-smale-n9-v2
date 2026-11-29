import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨12,-127⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_0 : checkTwoVarTree true (294912) (819200) (32768) (32768) (294912) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨11,41⟩ ⟨132,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leafQ3 5) (.leaf ⟨5,12⟩ ⟨96,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leaf ⟨5,12⟩ ⟨96,0⟩ ⟨0,0⟩ 2))))
private theorem c_1 : checkTwoVarTree true (360448) (819200) (32768) (32768) (294912) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (327680) (819200) (65536) (32768) (294912) (802816) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨4,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨2,7⟩ ⟨88,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,14⟩ ⟨160,0⟩ ⟨0,0⟩ 2)))
private theorem c_3 : checkTwoVarTree true (327680) (884736) (65536) (32768) (294912) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (327680) (851968) (65536) (65536) (294912) (802816) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_5 : checkTwoVarTree true (294912) (819200) (32768) (32768) (294912) (835584) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_6 : checkTwoVarTree true (360448) (819200) (32768) (32768) (294912) (835584) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (327680) (819200) (65536) (32768) (294912) (835584) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨2,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 2) (.leaf ⟨5,14⟩ ⟨200,-16⟩ ⟨0,0⟩ 2)) (.leafQ3 3)))
private theorem c_8 : checkTwoVarTree true (294912) (884736) (32768) (32768) (294912) (835584) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨6,13⟩ ⟨160,-16⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨5,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2))
private theorem c_9 : checkTwoVarTree true (360448) (884736) (32768) (32768) (294912) (835584) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (327680) (884736) (65536) (32768) (294912) (835584) (32768) (16384) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (327680) (851968) (65536) (65536) (294912) (835584) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (327680) (851968) (65536) (65536) (294912) (819200) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_13 : checkTwoVarTree true (294912) (819200) (32768) (32768) (360448) (802816) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨5,28⟩ ⟨168,24⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_14 : checkTwoVarTree true (360448) (819200) (32768) (32768) (344064) (802816) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_15 : checkTwoVarTree true (360448) (819200) (32768) (32768) (376832) (802816) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (360448) (819200) (32768) (32768) (360448) (802816) (32768) (16384) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_13 t_16
private theorem c_17 : checkTwoVarTree true (327680) (819200) (65536) (32768) (360448) (802816) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_13 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨2,7⟩ ⟨76,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leaf ⟨5,14⟩ ⟨176,-8⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨4,13⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_18 : checkTwoVarTree true (294912) (884736) (32768) (32768) (360448) (802816) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨5,13⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨5,13⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.leafQ3 4))) (.leaf ⟨5,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2))
private theorem c_19 : checkTwoVarTree true (360448) (884736) (32768) (32768) (360448) (802816) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (327680) (884736) (65536) (32768) (360448) (802816) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (327680) (851968) (65536) (65536) (360448) (802816) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_22 : checkTwoVarTree true (327680) (819200) (65536) (32768) (360448) (835584) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_23 : checkTwoVarTree true (294912) (884736) (32768) (32768) (360448) (835584) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨3,7⟩ ⟨96,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨5,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) (.leafQ3 4)))
private theorem c_24 : checkTwoVarTree true (360448) (884736) (32768) (32768) (360448) (835584) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (327680) (884736) (65536) (32768) (360448) (835584) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (327680) (851968) (65536) (65536) (360448) (835584) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitY3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (327680) (851968) (65536) (65536) (360448) (819200) (32768) (32768) t_27 = true := combine_splitY3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitX3 t_12 t_27
private theorem c_28 : checkTwoVarTree true (327680) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_12 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨13,25⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨13,21⟩ ⟨140,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨3,6⟩ ⟨44,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨15,25⟩ ⟨152,-8⟩ ⟨0,0⟩ 4))
private theorem c_29 : checkTwoVarTree true (458752) (819200) (65536) (32768) (294912) (802816) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨3,6⟩ ⟨44,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨3,6⟩ ⟨52,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 4) (.leafQ3 4))) (.splitY3 (.splitY2 (.leafQ3 6) (.leaf ⟨3,6⟩ ⟨52,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_30 : checkTwoVarTree true (425984) (819200) (32768) (32768) (294912) (835584) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨7,12⟩ ⟨92,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,12⟩ ⟨92,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨7,12⟩ ⟨104,0⟩ ⟨0,0⟩ 2))
private theorem c_31 : checkTwoVarTree true (491520) (819200) (32768) (32768) (294912) (835584) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (458752) (819200) (65536) (32768) (294912) (835584) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY3 t_29 t_32
private theorem c_33 : checkTwoVarTree true (458752) (819200) (65536) (32768) (294912) (819200) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨13,25⟩ ⟨144,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨13,26⟩ ⟨168,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨3,6⟩ ⟨44,0⟩ ⟨0,0⟩ 1)))
private theorem c_34 : checkTwoVarTree true (425984) (819200) (32768) (32768) (344064) (802816) (16384) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨3,6⟩ ⟨40,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨1,2⟩ ⟨15,0⟩ ⟨0,0⟩ 2)))
private theorem c_35 : checkTwoVarTree true (425984) (819200) (32768) (32768) (376832) (802816) (16384) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (425984) (819200) (32768) (32768) (360448) (802816) (32768) (16384) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨15,25⟩ ⟨160,-8⟩ ⟨0,0⟩ 2) (.leaf ⟨16,25⟩ ⟨152,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨7,12⟩ ⟨80,0⟩ ⟨0,0⟩ 2))
private theorem c_37 : checkTwoVarTree true (491520) (819200) (32768) (32768) (360448) (802816) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (458752) (819200) (65536) (32768) (360448) (802816) (32768) (16384) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨3,6⟩ ⟨52,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 5)))
private theorem c_39 : checkTwoVarTree true (425984) (819200) (32768) (32768) (360448) (835584) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨7,12⟩ ⟨82,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,12⟩ ⟨88,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 8) (.leaf ⟨7,12⟩ ⟨100,0⟩ ⟨0,0⟩ 1)))
private theorem c_40 : checkTwoVarTree true (491520) (819200) (32768) (32768) (344064) (835584) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨7,12⟩ ⟨88,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.leafQ3 3) (.leaf ⟨7,12⟩ ⟨98,0⟩ ⟨0,0⟩ 2)))
private theorem c_41 : checkTwoVarTree true (491520) (819200) (32768) (32768) (376832) (835584) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (491520) (819200) (32768) (32768) (360448) (835584) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (458752) (819200) (65536) (32768) (360448) (835584) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitY3 t_38 t_43
private theorem c_44 : checkTwoVarTree true (458752) (819200) (65536) (32768) (360448) (819200) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .splitX3 t_33 t_44
private theorem c_45 : checkTwoVarTree true (458752) (819200) (65536) (32768) (327680) (819200) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_33 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨6,13⟩ ⟨144,0⟩ ⟨0,0⟩ 2) (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.leaf ⟨6,13⟩ ⟨104,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitX3 (.leaf ⟨6,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,13⟩ ⟨144,0⟩ ⟨0,0⟩ 3)))
private theorem c_46 : checkTwoVarTree true (425984) (884736) (32768) (32768) (327680) (819200) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨7,13⟩ ⟨120,0⟩ ⟨0,0⟩ 1) (.leaf ⟨7,13⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,13⟩ ⟨160,0⟩ ⟨0,0⟩ 2))
private theorem c_47 : checkTwoVarTree true (491520) (884736) (32768) (32768) (327680) (819200) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (458752) (884736) (65536) (32768) (327680) (819200) (65536) (32768) t_48 = true := combine_splitX2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (458752) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_49 = true := combine_splitY2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitX2 t_28 t_49
private theorem c_50 : checkTwoVarTree true (393216) (851968) (131072) (65536) (327680) (819200) (65536) (32768) t_50 = true := combine_splitX2 (by decide) c_28 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨5,6⟩ ⟨176,-52⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨2,8⟩ ⟨192,28⟩ ⟨1,0⟩ 4) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨204,8⟩ ⟨1,1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitX3 (.leaf ⟨3,7⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨204,24⟩ ⟨1,0⟩ 5)))
private theorem c_51 : checkTwoVarTree true (327680) (950272) (65536) (32768) (327680) (819200) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨1,1⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨204,40⟩ ⟨1,1⟩ 2))
private theorem c_52 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (327680) (819200) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (327680) (983040) (65536) (65536) (327680) (819200) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨7,14⟩ ⟨200,0⟩ ⟨0,0⟩ 3) (.leaf ⟨3,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨5,8⟩ ⟨200,-8⟩ ⟨0,0⟩ 2)) .skip)
private theorem c_54 : checkTwoVarTree true (458752) (983040) (65536) (65536) (327680) (819200) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (393216) (983040) (131072) (65536) (327680) (819200) (65536) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_50 t_55
private theorem c_56 : checkTwoVarTree true (393216) (917504) (131072) (131072) (327680) (819200) (65536) (32768) t_56 = true := combine_splitY2 (by decide) c_50 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_57 : checkTwoVarTree true (327680) (819200) (65536) (32768) (294912) (868352) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_58 : checkTwoVarTree true (327680) (884736) (65536) (32768) (294912) (868352) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (327680) (851968) (65536) (65536) (294912) (868352) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) .skip) (.leafQ3 7))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4))))
private theorem c_60 : checkTwoVarTree true (327680) (851968) (65536) (65536) (294912) (901120) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (327680) (851968) (65536) (65536) (294912) (884736) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_62 : checkTwoVarTree true (327680) (819200) (65536) (32768) (360448) (868352) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_63 : checkTwoVarTree true (327680) (884736) (65536) (32768) (360448) (868352) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (327680) (851968) (65536) (65536) (360448) (868352) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_65 : checkTwoVarTree true (327680) (851968) (65536) (65536) (360448) (901120) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (327680) (851968) (65536) (65536) (360448) (884736) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_61 t_66
private theorem c_67 : checkTwoVarTree true (327680) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_61 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 8) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_68 : checkTwoVarTree true (425984) (819200) (32768) (32768) (294912) (868352) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨7,12⟩ ⟨104,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,12⟩ ⟨112,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨7,12⟩ ⟨124,0⟩ ⟨0,0⟩ 2) (.leaf ⟨2,3⟩ ⟨30,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_69 : checkTwoVarTree true (491520) (819200) (32768) (32768) (278528) (868352) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 5)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 3)))
private theorem c_70 : checkTwoVarTree true (491520) (819200) (32768) (32768) (311296) (868352) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (491520) (819200) (32768) (32768) (294912) (868352) (32768) (16384) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (458752) (819200) (65536) (32768) (294912) (868352) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨6,13⟩ ⟨176,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨1,0⟩ 2)) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨7,14⟩ ⟨176,0⟩ ⟨0,0⟩ 1)) (.leafQ3 5))) (.splitY2 (.leaf ⟨7,13⟩ ⟨144,8⟩ ⟨0,0⟩ 2) (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨0,0⟩ 1)))
private theorem c_73 : checkTwoVarTree true (458752) (884736) (65536) (32768) (294912) (868352) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (458752) (851968) (65536) (65536) (294912) (868352) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.leafQ3 3)) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip)) (.leafQ3 3))) (.splitY3 (.leafQ3 4) (.leafQ3 6)))
private theorem c_75 : checkTwoVarTree true (425984) (819200) (32768) (32768) (294912) (901120) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨7,12⟩ ⟨124,0⟩ ⟨15,-4⟩ 3) (.leaf ⟨2,3⟩ ⟨33,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 3) (.leafQ3 6)))
private theorem c_76 : checkTwoVarTree true (491520) (819200) (32768) (32768) (278528) (892928) (16384) (8192) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,6⟩ ⟨21,9⟩ ⟨44,8⟩ 3) (.leaf ⟨8,13⟩ ⟨56,-8⟩ ⟨95,-38⟩ 4)) (.leafQ3 4)) (.leaf ⟨8,12⟩ ⟨116,0⟩ ⟨31,-9⟩ 3)) (.splitX2 (.leafQ3 3) (.leaf ⟨8,12⟩ ⟨176,-8⟩ ⟨19,-6⟩ 2)))
private theorem c_77 : checkTwoVarTree true (491520) (819200) (32768) (32768) (278528) (909312) (16384) (8192) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (491520) (819200) (32768) (32768) (278528) (901120) (16384) (16384) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨4,6⟩ ⟨65,0⟩ ⟨0,0⟩ 2)) (.leafQ3 3)) (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 4) (.leafQ3 2))) (.leafQ3 3)))
private theorem c_79 : checkTwoVarTree true (491520) (819200) (32768) (32768) (311296) (901120) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (491520) (819200) (32768) (32768) (294912) (901120) (32768) (16384) t_80 = true := combine_splitX3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX2 t_75 t_80
private theorem c_81 : checkTwoVarTree true (458752) (819200) (65536) (32768) (294912) (901120) (32768) (16384) t_81 = true := combine_splitX2 (by decide) c_75 c_80
private def t_82 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨192,-16⟩ ⟨7,-3⟩ 5) (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨3,-1⟩ 1)) (.splitY3 (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨0,0⟩ 4) (.leafQ3 3))))
private theorem c_82 : checkTwoVarTree true (458752) (884736) (65536) (32768) (294912) (901120) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (458752) (851968) (65536) (65536) (294912) (901120) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_74 t_83
private theorem c_84 : checkTwoVarTree true (458752) (851968) (65536) (65536) (294912) (884736) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_74 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_85 : checkTwoVarTree true (425984) (819200) (32768) (32768) (360448) (868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_86 : checkTwoVarTree true (491520) (819200) (32768) (32768) (360448) (868352) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (458752) (819200) (65536) (32768) (360448) (868352) (32768) (16384) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨6,13⟩ ⟨176,0⟩ ⟨0,0⟩ 1)) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_88 : checkTwoVarTree true (425984) (884736) (32768) (32768) (360448) (868352) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX3 (.leaf ⟨7,13⟩ ⟨144,0⟩ ⟨0,0⟩ 7) (.splitY3 (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leaf ⟨7,13⟩ ⟨144,0⟩ ⟨0,0⟩ 1))))
private theorem c_89 : checkTwoVarTree true (491520) (884736) (32768) (32768) (360448) (868352) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (458752) (884736) (65536) (32768) (360448) (868352) (32768) (16384) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitY2 t_87 t_90
private theorem c_91 : checkTwoVarTree true (458752) (851968) (65536) (65536) (360448) (868352) (32768) (16384) t_91 = true := combine_splitY2 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_92 : checkTwoVarTree true (458752) (819200) (65536) (32768) (360448) (901120) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_93 : checkTwoVarTree true (458752) (884736) (65536) (32768) (360448) (901120) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (458752) (851968) (65536) (65536) (360448) (901120) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_91 t_94
private theorem c_95 : checkTwoVarTree true (458752) (851968) (65536) (65536) (360448) (884736) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitX3 t_84 t_95
private theorem c_96 : checkTwoVarTree true (458752) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_84 c_95
private def t_97 : TwoVarTree := .splitX2 t_67 t_96
private theorem c_97 : checkTwoVarTree true (393216) (851968) (131072) (65536) (327680) (884736) (65536) (32768) t_97 = true := combine_splitX2 (by decide) c_67 c_96
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2) (.leafQ3 4)) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2)))
private theorem c_98 : checkTwoVarTree true (327680) (950272) (65536) (32768) (294912) (868352) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 1)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3) (.leafQ3 2))))
private theorem c_99 : checkTwoVarTree true (327680) (950272) (65536) (32768) (294912) (901120) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (327680) (950272) (65536) (32768) (294912) (884736) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨3,1⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨204,0⟩ ⟨1,0⟩ 2))
private theorem c_101 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (294912) (884736) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (327680) (983040) (65536) (65536) (294912) (884736) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 2) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨3,1⟩ 2)))
private theorem c_103 : checkTwoVarTree true (327680) (950272) (65536) (32768) (360448) (868352) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,24⟩ ⟨1,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨3,1⟩ 2))
private theorem c_104 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (360448) (868352) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY2 t_103 t_104
private theorem c_105 : checkTwoVarTree true (327680) (983040) (65536) (65536) (360448) (868352) (32768) (16384) t_105 = true := combine_splitY2 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,1⟩ 5) .skip) (.leaf ⟨0,0⟩ ⟨200,8⟩ ⟨3,1⟩ 4)))
private theorem c_106 : checkTwoVarTree true (327680) (983040) (65536) (65536) (360448) (901120) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (327680) (983040) (65536) (65536) (360448) (884736) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX3 t_102 t_107
private theorem c_108 : checkTwoVarTree true (327680) (983040) (65536) (65536) (327680) (884736) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_102 c_107
private def t_109 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨3,-1⟩ 2) (.leafQ3 3)))) (.splitX3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨1,0⟩ 3)))
private theorem c_109 : checkTwoVarTree true (425984) (950272) (32768) (32768) (327680) (884736) (65536) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨1,0⟩ 2) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 3)) .skip)
private theorem c_110 : checkTwoVarTree true (491520) (950272) (32768) (32768) (327680) (884736) (65536) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX2 t_109 t_110
private theorem c_111 : checkTwoVarTree true (458752) (950272) (65536) (32768) (327680) (884736) (65536) (32768) t_111 = true := combine_splitX2 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .skip
private theorem c_112 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (327680) (884736) (65536) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitY2 t_111 t_112
private theorem c_113 : checkTwoVarTree true (458752) (983040) (65536) (65536) (327680) (884736) (65536) (32768) t_113 = true := combine_splitY2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX2 t_108 t_113
private theorem c_114 : checkTwoVarTree true (393216) (983040) (131072) (65536) (327680) (884736) (65536) (32768) t_114 = true := combine_splitX2 (by decide) c_108 c_113
private def t_115 : TwoVarTree := .splitY2 t_97 t_114
private theorem c_115 : checkTwoVarTree true (393216) (917504) (131072) (131072) (327680) (884736) (65536) (32768) t_115 = true := combine_splitY2 (by decide) c_97 c_114
private def t_116 : TwoVarTree := .splitY3 t_56 t_115
private theorem c_116 : checkTwoVarTree true (393216) (917504) (131072) (131072) (327680) (851968) (65536) (65536) t_116 = true := combine_splitY3 (by decide) c_56 c_115

def s3_tree_344 : TwoVarTree := t_116
theorem s3_cert_344 : checkTwoVarTree true (393216) (917504) (131072) (131072) (327680) (851968) (65536) (65536) s3_tree_344 = true := c_116

end DualSmale
