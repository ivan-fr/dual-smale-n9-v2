import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_0 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (294912) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_1 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (294912) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨1,-64⟩ 2) (.splitY2 (.leafQ3 3) (.leaf ⟨2,8⟩ ⟨10,-17⟩ ⟨98,0⟩ 3))) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨3,8⟩ ⟨7,-14⟩ ⟨104,-12⟩ 3)) (.splitY2 (.leafQ3 3) (.leaf ⟨0,3⟩ ⟨10,-8⟩ ⟨192,40⟩ 3))))
private theorem c_2 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (294912) (835584) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 5))
private theorem c_3 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (294912) (835584) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (294912) (835584) (32768) (16384) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (294912) (835584) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY3 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (294912) (819200) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 4) (.splitY3 (.leaf ⟨7,22⟩ ⟨4,-8⟩ ⟨200,-16⟩ 4) (.splitY2 (.leafQ3 4) (.leaf ⟨3,6⟩ ⟨2,-5⟩ ⟨204,-32⟩ 3))))
private theorem c_7 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (360448) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,10⟩ ⟨0,0⟩ ⟨32,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨9,34⟩ ⟨5,-6⟩ ⟨208,-8⟩ 4) (.leaf ⟨9,43⟩ ⟨9,-12⟩ ⟨212,-4⟩ 3)) (.leafQ3 6)))
private theorem c_8 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (360448) (802816) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (360448) (802816) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 4) (.splitX2 (.leaf ⟨17,54⟩ ⟨31,-57⟩ ⟨38,0⟩ 2) (.leaf ⟨12,38⟩ ⟨16,-35⟩ ⟨64,-8⟩ 3))) (.splitY3 (.leaf ⟨8,39⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨2,3⟩ ⟨3,-5⟩ ⟨144,-16⟩ 4)))
private theorem c_10 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (360448) (802816) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨-9,-11⟩ ⟨0,0⟩ 2) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_11 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (360448) (802816) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (360448) (802816) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (360448) (802816) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_14 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (360448) (835584) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨1,3⟩ ⟨5,-6⟩ ⟨136,4⟩ 3)) (.leafQ3 5)) (.splitY3 (.leafQ3 7) (.leafQ3 3))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_15 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (360448) (835584) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (360448) (835584) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (360448) (819200) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX3 t_6 t_17
private theorem c_18 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_6 c_17
private def t_19 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))
private theorem c_19 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (294912) (802816) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_20 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (294912) (835584) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_21 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (294912) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (294912) (835584) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (294912) (819200) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨-9,-12⟩ ⟨0,0⟩ 2) (.leaf ⟨5,40⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨10,39⟩ ⟨0,0⟩ ⟨122,-16⟩ 4) (.leafQ3 3)) (.leafQ3 5)))
private theorem c_24 : checkTwoVarTree true (-360448) (819200) (32768) (32768) (360448) (802816) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨6,39⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 6)) (.splitY3 (.leaf ⟨11,39⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 4)))
private theorem c_25 : checkTwoVarTree true (-294912) (819200) (32768) (32768) (360448) (802816) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (360448) (802816) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_27 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (360448) (802816) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (360448) (802816) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 6)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 5)))
private theorem c_29 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (360448) (835584) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_30 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (360448) (835584) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (360448) (835584) (32768) (16384) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (360448) (819200) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := .splitX3 t_23 t_32
private theorem c_33 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_23 c_32
private def t_34 : TwoVarTree := .splitX2 t_18 t_33
private theorem c_34 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (327680) (819200) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_18 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨-3,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY2 (.leaf ⟨-25,26⟩ ⟨76,0⟩ ⟨49,75⟩ 2) .skip) (.leaf ⟨-72,43⟩ ⟨144,32⟩ ⟨43,107⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨-7,26⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-9,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨5,39⟩ ⟨51,-59⟩ ⟨38,8⟩ 2) (.leaf ⟨-67,47⟩ ⟨128,8⟩ ⟨59,113⟩ 3)))) .skip)
private theorem c_35 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (294912) (819200) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-3,20⟩ ⟨32,0⟩ ⟨0,0⟩ 2) (.leaf ⟨12,30⟩ ⟨19,-39⟩ ⟨62,-10⟩ 2)) (.leaf ⟨-4,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨-11,-63⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-9,10⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_36 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (294912) (802816) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,31⟩ ⟨33,-37⟩ ⟨38,2⟩ 3) (.leafQ3 3)) (.splitX2 (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,21⟩ ⟨46,-35⟩ ⟨38,12⟩ 2)))
private theorem c_37 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (278528) (835584) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 6) (.splitX2 (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,21⟩ ⟨26,-42⟩ ⟨38,0⟩ 2))) (.splitY2 (.leafQ3 3) (.leaf ⟨-25,24⟩ ⟨92,4⟩ ⟨61,113⟩ 6)))
private theorem c_38 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (311296) (835584) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (294912) (835584) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (294912) (819200) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX2 t_35 t_40
private theorem c_41 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (294912) (819200) (32768) (32768) t_41 = true := combine_splitX2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨12,41⟩ ⟨32,-55⟩ ⟨38,0⟩ 2) .skip) (.leaf ⟨15,58⟩ ⟨43,-74⟩ ⟨54,0⟩ 2)) (.splitX3 (.leaf ⟨12,46⟩ ⟨35,-56⟩ ⟨38,0⟩ 2) (.leaf ⟨-85,62⟩ ⟨128,12⟩ ⟨45,100⟩ 3))) .skip)
private theorem c_42 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (360448) (802816) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-85,46⟩ ⟨112,32⟩ ⟨37,107⟩ 2) (.leaf ⟨16,42⟩ ⟨20,-49⟩ ⟨84,-16⟩ 3)) (.splitY3 (.leaf ⟨5,28⟩ ⟨16,-26⟩ ⟨70,0⟩ 4) (.leafQ3 4)))
private theorem c_43 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (360448) (802816) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,32⟩ ⟨38,-48⟩ ⟨38,8⟩ 2)) (.splitX3 (.leaf ⟨1,20⟩ ⟨20,-25⟩ ⟨38,2⟩ 2) (.splitY3 (.leaf ⟨4,12⟩ ⟨10,-17⟩ ⟨6,0⟩ 3) (.leafQ3 3))))
private theorem c_44 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (360448) (802816) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (360448) (802816) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (360448) (802816) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨3,8⟩ ⟨9,-17⟩ ⟨64,0⟩ 4) (.leaf ⟨5,14⟩ ⟨19,-31⟩ ⟨218,0⟩ 3)) .skip) (.splitY3 (.splitY2 (.leaf ⟨4,17⟩ ⟨17,-25⟩ ⟨204,8⟩ 3) .skip) (.splitY2 (.leaf ⟨2,3⟩ ⟨6,-9⟩ ⟨192,-24⟩ 2) .skip)))
private theorem c_47 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (360448) (835584) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨5,20⟩ ⟨23,-34⟩ ⟨38,0⟩ 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 5))) (.splitY3 (.leaf ⟨1,2⟩ ⟨5,-6⟩ ⟨136,6⟩ 4) (.leafQ3 4)))
private theorem c_48 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (360448) (835584) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (360448) (835584) (32768) (16384) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY3 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (360448) (819200) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitX3 t_41 t_50
private theorem c_51 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (327680) (819200) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_41 c_50
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (327680) (819200) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (327680) (819200) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨-8,-11⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY2 (.leaf ⟨-4,47⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨-11,75⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-3,24⟩ ⟨64,0⟩ ⟨0,0⟩ 2)))) (.splitY2 (.splitX3 (.leaf ⟨-33,99⟩ ⟨124,-34⟩ ⟨35,22⟩ 5) (.leafQ3 3)) (.leaf ⟨32,0⟩ ⟨-8,-31⟩ ⟨0,0⟩ 3)))
private theorem c_54 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (294912) (802816) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-14,25⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.leaf ⟨-7,12⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-22,45⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_55 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (294912) (802816) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (294912) (802816) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 2)) (.leafQ3 6)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_57 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (294912) (835584) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitY2 (.leafQ3 5) .skip)) .skip) (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip))
private theorem c_58 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (294912) (835584) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (294912) (835584) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (294912) (819200) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 5) (.leaf ⟨-12,75⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.leafQ3 6)) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨112,32⟩ ⟨-68,-133⟩ ⟨31,-62⟩ 5)) (.leafQ3 4)))
private theorem c_61 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (360448) (802816) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX3 (.leafQ3 4) (.leafQ3 4))
private theorem c_62 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (360448) (802816) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (360448) (802816) (32768) (16384) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-15,23⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨7,16⟩ ⟨21,-32⟩ ⟨62,-4⟩ 2)) .skip) (.splitY2 (.leaf ⟨3,8⟩ ⟨9,-13⟩ ⟨4,0⟩ 3) .skip)) .skip) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-14,23⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-21,43⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leafQ3 5)) .skip))
private theorem c_64 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (360448) (802816) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (360448) (802816) (32768) (16384) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_66 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (360448) (835584) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨-6,5⟩ ⟨16,2⟩ ⟨4,5⟩ 5) (.leafQ3 3)) .skip) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip))) (.splitX3 (.leafQ3 6) (.leafQ3 4)))
private theorem c_67 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (360448) (835584) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (360448) (835584) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (360448) (819200) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX3 t_60 t_69
private theorem c_70 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (327680) (819200) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_60 c_69
private def t_71 : TwoVarTree := .splitX2 t_53 t_70
private theorem c_71 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (327680) (819200) (65536) (32768) t_71 = true := combine_splitX2 (by decide) c_53 c_70
private def t_72 : TwoVarTree := .splitY2 t_34 t_71
private theorem c_72 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (327680) (819200) (65536) (32768) t_72 = true := combine_splitY2 (by decide) c_34 c_71
private def t_73 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_73 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (294912) (868352) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_74 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (294912) (868352) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (294912) (868352) (32768) (16384) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_76 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (294912) (901120) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitY3 t_75 t_76
private theorem c_77 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (294912) (884736) (32768) (32768) t_77 = true := combine_splitY3 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_78 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (360448) (868352) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 7) (.leafQ3 6)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_79 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (360448) (901120) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (360448) (884736) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitX3 t_77 t_80
private theorem c_81 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_77 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_82 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (294912) (868352) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX2 (.leafQ3 4) (.leafQ3 4)))
private theorem c_83 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (294912) (901120) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitY3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (294912) (884736) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_85 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (360448) (868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_86 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (360448) (901120) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (360448) (884736) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX3 t_84 t_87
private theorem c_88 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX2 t_81 t_88
private theorem c_89 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (327680) (884736) (65536) (32768) t_89 = true := combine_splitX2 (by decide) c_81 c_88
private def t_90 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨4,15⟩ ⟨21,-34⟩ ⟨140,-16⟩ 3) .skip) (.splitY2 (.leafQ3 5) .skip)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨12,-11⟩ ⟨200,20⟩ 3) .skip) (.leaf ⟨0,3⟩ ⟨11,-15⟩ ⟨200,0⟩ 4))) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))) .skip)
private theorem c_90 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (294912) (868352) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨13,-18⟩ ⟨184,-2⟩ 4) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,2⟩ ⟨5,-14⟩ ⟨164,-52⟩ 3) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip)
private theorem c_91 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (294912) (901120) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (294912) (884736) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.leaf ⟨1,2⟩ ⟨9,-11⟩ ⟨196,16⟩ 3)) (.splitY3 (.leaf ⟨1,3⟩ ⟨7,-10⟩ ⟨212,-10⟩ 3) (.leaf ⟨0,2⟩ ⟨6,-7⟩ ⟨166,6⟩ 4))) (.splitX3 (.leafQ3 6) (.leafQ3 4))) .skip)
private theorem c_93 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (360448) (868352) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 5)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip)
private theorem c_94 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (360448) (901120) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (360448) (884736) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX3 t_92 t_95
private theorem c_96 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (327680) (884736) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_92 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_97 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (294912) (868352) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_98 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (294912) (868352) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (294912) (868352) (32768) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_100 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (294912) (901120) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY3 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (294912) (884736) (32768) (32768) t_101 = true := combine_splitY3 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 6) (.leafQ3 5)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 5)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_102 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (360448) (868352) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_103 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (360448) (901120) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (360448) (884736) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitX3 t_101 t_104
private theorem c_105 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (327680) (884736) (65536) (32768) t_105 = true := combine_splitX3 (by decide) c_101 c_104
private def t_106 : TwoVarTree := .splitX2 t_96 t_105
private theorem c_106 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (327680) (884736) (65536) (32768) t_106 = true := combine_splitX2 (by decide) c_96 c_105
private def t_107 : TwoVarTree := .splitY2 t_89 t_106
private theorem c_107 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (327680) (884736) (65536) (32768) t_107 = true := combine_splitY2 (by decide) c_89 c_106
private def t_108 : TwoVarTree := .splitY3 t_72 t_107
private theorem c_108 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (327680) (851968) (65536) (65536) t_108 = true := combine_splitY3 (by decide) c_72 c_107

def s3_tree_137 : TwoVarTree := t_108
theorem s3_cert_137 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (327680) (851968) (65536) (65536) s3_tree_137 = true := c_108

end DualSmale
