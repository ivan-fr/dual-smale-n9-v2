import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨5,13⟩ ⟨3,-4⟩ ⟨212,-10⟩ 3) (.leafQ3 4)) (.splitY3 (.leaf ⟨4,8⟩ ⟨1,-3⟩ ⟨212,-8⟩ 4) (.leaf ⟨3,6⟩ ⟨1,-3⟩ ⟨212,4⟩ 4)))
private theorem c_0 : checkTwoVarTree true (-491520) (819200) (32768) (32768) (425984) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨6,39⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨2,8⟩ ⟨2,-3⟩ ⟨200,16⟩ 4)) (.leafQ3 3)))
private theorem c_1 : checkTwoVarTree true (-425984) (819200) (32768) (32768) (425984) (802816) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitX2 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (425984) (802816) (32768) (16384) t_2 = true := combine_splitX2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,40⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_3 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (425984) (802816) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (425984) (802816) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 4)) (.splitX3 (.leafQ3 4) (.leafQ3 4))) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_5 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (425984) (835584) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (425984) (819200) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,7⟩ ⟨0,-3⟩ ⟨214,6⟩ 3) (.leaf ⟨2,5⟩ ⟨0,-3⟩ ⟨214,30⟩ 3)) (.leafQ3 6)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_7 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (491520) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_8 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (491520) (802816) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (491520) (802816) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_10 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (491520) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (491520) (819200) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := .splitX3 t_6 t_11
private theorem c_12 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (458752) (819200) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_6 c_11
private def t_13 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_13 : checkTwoVarTree true (-360448) (819200) (32768) (32768) (425984) (802816) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,5⟩ ⟨0,0⟩ ⟨16,0⟩ 6) (.leafQ3 3)) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_14 : checkTwoVarTree true (-294912) (819200) (32768) (32768) (425984) (802816) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (425984) (802816) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 5)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_16 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (425984) (802816) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (425984) (802816) (32768) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 4) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_18 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (425984) (835584) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (425984) (819200) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_20 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (491520) (802816) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_21 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (491520) (835584) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (491520) (819200) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (458752) (819200) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX2 t_12 t_23
private theorem c_24 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (458752) (819200) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_12 c_23
private def t_25 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨4,12⟩ ⟨7,-18⟩ ⟨100,0⟩ 3) (.leaf ⟨1,4⟩ ⟨6,-8⟩ ⟨208,12⟩ 3)) .skip) (.splitY3 (.leaf ⟨1,4⟩ ⟨4,-7⟩ ⟨136,8⟩ 4) (.leaf ⟨0,8⟩ ⟨9,-8⟩ ⟨200,56⟩ 3)))
private theorem c_25 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (425984) (802816) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨4,8⟩ ⟨9,-17⟩ ⟨88,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leaf ⟨3,7⟩ ⟨11,-15⟩ ⟨204,4⟩ 3))) (.splitY3 (.leaf ⟨1,8⟩ ⟨9,-8⟩ ⟨200,54⟩ 5) (.leafQ3 5)))
private theorem c_26 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (425984) (802816) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (425984) (802816) (32768) (16384) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .skip
private theorem c_28 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (425984) (802816) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (425984) (802816) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) .skip) (.leaf ⟨1,2⟩ ⟨3,-5⟩ ⟨106,-10⟩ 3)) (.splitY3 (.leaf ⟨1,5⟩ ⟨7,-8⟩ ⟨204,52⟩ 3) (.leaf ⟨3,4⟩ ⟨6,-8⟩ ⟨214,-8⟩ 3))) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 5))) .skip)
private theorem c_30 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (425984) (835584) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (425984) (819200) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,7⟩ ⟨5,-10⟩ ⟨212,-4⟩ 3) (.leaf ⟨1,3⟩ ⟨3,-4⟩ ⟨204,-16⟩ 4)) (.splitY3 (.leafQ3 5) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))) .skip)
private theorem c_32 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (491520) (802816) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip)
private theorem c_33 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (491520) (835584) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (491520) (819200) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX3 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (458752) (819200) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_36 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (425984) (802816) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨-17,23⟩ ⟨54,0⟩ ⟨21,33⟩ 7) (.leafQ3 4)) .skip) (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.splitY2 (.leafQ3 3) .skip))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4)) (.splitY3 (.leafQ3 5) (.leafQ3 3))))
private theorem c_37 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (425984) (802816) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (425984) (802816) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_39 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (425984) (835584) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4)) (.splitY3 (.leafQ3 6) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_40 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (425984) (835584) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (425984) (835584) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitY3 t_38 t_41
private theorem c_42 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (425984) (819200) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_38 c_41
private def t_43 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_43 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (491520) (802816) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 7)) (.splitY3 (.leafQ3 5) (.leafQ3 3))) (.splitX3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_44 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (491520) (802816) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (491520) (802816) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_46 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (491520) (835584) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (491520) (819200) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX3 t_42 t_47
private theorem c_48 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (458752) (819200) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_42 c_47
private def t_49 : TwoVarTree := .splitX2 t_35 t_48
private theorem c_49 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (458752) (819200) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_35 c_48
private def t_50 : TwoVarTree := .splitY2 t_24 t_49
private theorem c_50 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (458752) (819200) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_24 c_49
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 7)))
private theorem c_51 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (425984) (868352) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_52 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (425984) (901120) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (425984) (884736) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 6) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.leafQ3 6)))
private theorem c_54 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (491520) (884736) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (458752) (884736) (65536) (32768) t_55 = true := combine_splitX3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.leafQ3 5) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 5))))
private theorem c_56 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (458752) (884736) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (458752) (884736) (65536) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨4,-6⟩ ⟨150,-12⟩ 3) (.leafQ3 3)) (.leafQ3 8)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) .skip))
private theorem c_58 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (425984) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) .skip) (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 2)) .skip))
private theorem c_59 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (491520) (884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (458752) (884736) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_61 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (425984) (868352) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leafQ3 2)))
private theorem c_62 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (425984) (901120) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (425984) (884736) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 3) (.leafQ3 2))))
private theorem c_64 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (491520) (884736) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (458752) (884736) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (458752) (884736) (65536) (32768) t_66 = true := combine_splitX2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := .splitY2 t_57 t_66
private theorem c_67 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (458752) (884736) (65536) (32768) t_67 = true := combine_splitY2 (by decide) c_57 c_66
private def t_68 : TwoVarTree := .splitY3 t_50 t_67
private theorem c_68 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (458752) (851968) (65536) (65536) t_68 = true := combine_splitY3 (by decide) c_50 c_67

def s3_tree_138 : TwoVarTree := t_68
theorem s3_cert_138 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (458752) (851968) (65536) (65536) s3_tree_138 = true := c_68

end DualSmale
