import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_0 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (65536) (819200) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_1 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (65536) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨-7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨-17,-23⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) .skip)))
private theorem c_2 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (65536) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (65536) (819200) (65536) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (65536) (819200) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-14⟩ 3) (.splitX2 (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leafQ3 4)))
private theorem c_5 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (32768) (868352) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 2)))
private theorem c_6 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (32768) (901120) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (32768) (884736) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-4,-15⟩ 6) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 6) (.splitY3 (.leafQ3 5) (.leafQ3 3))) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_8 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (98304) (868352) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_9 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (98304) (901120) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (98304) (884736) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX3 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (65536) (884736) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-10,-11⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,-15⟩ 3)) (.splitX2 (.leafQ3 7) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_12 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (32768) (868352) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_13 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (32768) (901120) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (32768) (884736) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_15 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (98304) (868352) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 7)) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_16 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (98304) (901120) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (98304) (884736) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX3 t_14 t_17
private theorem c_18 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (65536) (884736) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitX2 t_11 t_18
private theorem c_19 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (65536) (884736) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_11 c_18
private def t_20 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-4⟩ ⟨2,1⟩ 3) (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨6,5⟩ 4)) (.splitY3 (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.leafQ3 2) (.leafQ3 3)))) .skip)
private theorem c_20 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (65536) (884736) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨3,2⟩ 5) (.leafQ3 2)) (.splitY3 (.splitX2 (.leaf ⟨-1,14⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leafQ3 2)) (.leafQ3 2)))
private theorem c_21 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (65536) (884736) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX3 (.leaf ⟨0,0⟩ ⟨208,-4⟩ ⟨3,2⟩ 7) (.splitX2 (.leaf ⟨-4,11⟩ ⟨96,-6⟩ ⟨4,3⟩ 3) (.splitY3 (.leaf ⟨-7,13⟩ ⟨108,0⟩ ⟨0,0⟩ 4) (.leafQ3 2))))
private theorem c_22 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (65536) (884736) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (65536) (884736) (65536) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitX2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (65536) (884736) (65536) (32768) t_24 = true := combine_splitX2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (65536) (884736) (65536) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (65536) (884736) (65536) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨-7,12⟩ ⟨108,8⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 2)) (.leafQ3 2)) (.leaf ⟨-7,12⟩ ⟨160,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitY3 (.leaf ⟨-5,13⟩ ⟨124,-16⟩ ⟨0,0⟩ 6) (.leafQ3 2)) (.leaf ⟨-5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 7)))
private theorem c_27 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (32768) (884736) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.leafQ3 3) (.leaf ⟨-7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leaf ⟨-1,2⟩ ⟨18,0⟩ ⟨0,0⟩ 5))) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_28 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (98304) (884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (65536) (884736) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨14,7⟩ 3) (.leaf ⟨-7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) .skip) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨148,10⟩ ⟨1,1⟩ 3) (.leaf ⟨-6,13⟩ ⟨180,-12⟩ ⟨0,0⟩ 6)) .skip))
private theorem c_30 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (65536) (884736) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (65536) (884736) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX2 t_26 t_31
private theorem c_32 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (65536) (884736) (65536) (32768) t_32 = true := combine_splitX2 (by decide) c_26 c_31
private def t_33 : TwoVarTree := .splitY2 t_19 t_32
private theorem c_33 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (65536) (884736) (65536) (32768) t_33 = true := combine_splitY2 (by decide) c_19 c_32
private def t_34 : TwoVarTree := .splitY3 t_4 t_33
private theorem c_34 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (65536) (851968) (65536) (65536) t_34 = true := combine_splitY3 (by decide) c_4 c_33
private def t_35 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_35 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (163840) (819200) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_36 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (229376) (802816) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,-32⟩ 3)) (.splitX3 (.leafQ3 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-1,-64⟩ 3)))
private theorem c_37 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (229376) (835584) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 5)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨32,-51⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,23⟩ ⟨23,-36⟩ ⟨78,-10⟩ 3)))
private theorem c_38 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (212992) (835584) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨-1,-32⟩ 3) (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨-10,-9⟩ ⟨0,0⟩ 1) (.leaf ⟨-58,40⟩ ⟨96,20⟩ ⟨51,93⟩ 5)) (.leaf ⟨-17,19⟩ ⟨46,0⟩ ⟨20,27⟩ 4)) (.leaf ⟨4,23⟩ ⟨17,-31⟩ ⟨102,-16⟩ 3)))
private theorem c_39 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (245760) (835584) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (229376) (835584) (32768) (16384) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-10⟩ ⟨0,0⟩ 2) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_41 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (229376) (835584) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (229376) (835584) (32768) (16384) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_37 t_42
private theorem c_43 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (229376) (835584) (32768) (16384) t_43 = true := combine_splitY2 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitY3 t_36 t_43
private theorem c_44 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (229376) (819200) (32768) (32768) t_44 = true := combine_splitY3 (by decide) c_36 c_43
private def t_45 : TwoVarTree := .splitX3 t_35 t_44
private theorem c_45 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (196608) (819200) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_35 c_44
private def t_46 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_46 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (163840) (819200) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_47 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (229376) (802816) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.leaf ⟨128,0⟩ ⟨-9,-12⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.splitX3 (.leafQ3 5) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_48 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (229376) (835584) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_49 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (229376) (835584) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (229376) (835584) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (229376) (819200) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX3 t_46 t_51
private theorem c_52 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (196608) (819200) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_46 c_51
private def t_53 : TwoVarTree := .splitX2 t_45 t_52
private theorem c_53 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (196608) (819200) (65536) (32768) t_53 = true := combine_splitX2 (by decide) c_45 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-2,15⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-3,14⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY2 (.leaf ⟨-6,27⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-3,14⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_54 : checkTwoVarTree true (-491520) (950272) (32768) (32768) (196608) (819200) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨-7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_55 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (163840) (819200) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨-4,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-22,20⟩ ⟨50,4⟩ ⟨37,49⟩ 2))) (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_56 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (229376) (819200) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-425984) (933888) (32768) (16384) (196608) (819200) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX3 (.leaf ⟨-2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-2,3⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_58 : checkTwoVarTree true (-425984) (966656) (32768) (16384) (196608) (819200) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-425984) (950272) (32768) (32768) (196608) (819200) (65536) (32768) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX2 t_54 t_59
private theorem c_60 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (196608) (819200) (65536) (32768) t_60 = true := combine_splitX2 (by decide) c_54 c_59
private def t_61 : TwoVarTree := .skip
private theorem c_61 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (196608) (819200) (65536) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitY2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (196608) (819200) (65536) (32768) t_62 = true := combine_splitY2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitY2 (.leaf ⟨-3,23⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-6,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_63 : checkTwoVarTree true (-360448) (933888) (32768) (16384) (196608) (819200) (65536) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX3 (.leaf ⟨-7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX2 (.leaf ⟨-7,11⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitY2 (.splitY3 (.leaf ⟨-7,12⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leafQ3 2)) (.splitY3 (.leaf ⟨-14,25⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_64 : checkTwoVarTree true (-360448) (966656) (32768) (16384) (196608) (819200) (65536) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-360448) (950272) (32768) (32768) (196608) (819200) (65536) (32768) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨-16,-23⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨-6,13⟩ ⟨60,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-12,25⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.leaf ⟨16,0⟩ ⟨-2,-3⟩ ⟨0,0⟩ 1) (.leaf ⟨-13,24⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_66 : checkTwoVarTree true (-294912) (950272) (32768) (32768) (196608) (819200) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (196608) (819200) (65536) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-7,14⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip) (.splitY2 (.splitX3 (.leaf ⟨-6,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-13,25⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip))
private theorem c_68 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (196608) (819200) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (196608) (819200) (65536) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_62 t_69
private theorem c_70 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (196608) (819200) (65536) (32768) t_70 = true := combine_splitX2 (by decide) c_62 c_69
private def t_71 : TwoVarTree := .splitY2 t_53 t_70
private theorem c_71 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (196608) (819200) (65536) (32768) t_71 = true := combine_splitY2 (by decide) c_53 c_70
private def t_72 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_72 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (163840) (868352) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨2,17⟩ ⟨27,-31⟩ ⟨54,0⟩ 6) (.leafQ3 2))) (.leafQ3 3)))
private theorem c_73 : checkTwoVarTree true (-491520) (884736) (32768) (32768) (163840) (868352) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX3 (.leafQ3 2) (.leafQ3 3))
private theorem c_74 : checkTwoVarTree true (-425984) (884736) (32768) (32768) (163840) (868352) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (163840) (868352) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY2 t_72 t_75
private theorem c_76 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (163840) (868352) (32768) (16384) t_76 = true := combine_splitY2 (by decide) c_72 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_77 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (163840) (901120) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (163840) (884736) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_79 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (229376) (868352) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 6)) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_80 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (229376) (868352) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (229376) (868352) (32768) (16384) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_82 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (229376) (901120) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (229376) (884736) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX3 t_78 t_83
private theorem c_84 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (196608) (884736) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_78 c_83
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_85 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (163840) (868352) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 4) (.leafQ3 4)))
private theorem c_86 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (163840) (901120) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (163840) (884736) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_88 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (229376) (868352) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 4) (.leafQ3 5)))
private theorem c_89 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (229376) (901120) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (229376) (884736) (32768) (32768) t_90 = true := combine_splitY3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX3 t_87 t_90
private theorem c_91 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (196608) (884736) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_87 c_90
private def t_92 : TwoVarTree := .splitX2 t_84 t_91
private theorem c_92 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (196608) (884736) (65536) (32768) t_92 = true := combine_splitX2 (by decide) c_84 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨9,12⟩ 5) (.splitY2 (.leaf ⟨-5,27⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) .skip) (.splitX3 (.leafQ3 6) (.splitY3 (.leafQ3 5) (.leafQ3 3))))
private theorem c_93 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (163840) (868352) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 3)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_94 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (163840) (901120) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-458752) (950272) (65536) (32768) (163840) (884736) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (-458752) (1015808) (65536) (32768) (163840) (884736) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (163840) (884736) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-31,23⟩ ⟨112,20⟩ ⟨63,109⟩ 2) (.leafQ3 4)) (.splitY3 (.leaf ⟨-23,20⟩ ⟨74,4⟩ ⟨33,55⟩ 4) (.leafQ3 6))) .skip) (.splitX3 (.splitY3 (.leafQ3 6) (.leafQ3 3)) (.splitY3 (.leafQ3 7) (.leafQ3 3)))) .skip)
private theorem c_98 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (229376) (868352) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,4⟩ ⟨25,-30⟩ ⟨184,0⟩ 7) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 4))) (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip)
private theorem c_99 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (229376) (901120) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY3 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (229376) (884736) (32768) (32768) t_100 = true := combine_splitY3 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitX3 t_97 t_100
private theorem c_101 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (196608) (884736) (65536) (32768) t_101 = true := combine_splitX3 (by decide) c_97 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leaf ⟨-7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨-6,13⟩ ⟨106,0⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_102 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (163840) (868352) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitY2 (.leafQ3 2) .skip) (.splitY2 (.leafQ3 2) .skip)))
private theorem c_103 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (163840) (901120) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (163840) (884736) (32768) (32768) t_104 = true := combine_splitY3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨-7,12⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_105 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (229376) (868352) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5)))
private theorem c_106 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (229376) (901120) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (229376) (884736) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitX3 t_104 t_107
private theorem c_108 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (196608) (884736) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_104 c_107
private def t_109 : TwoVarTree := .splitX2 t_101 t_108
private theorem c_109 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (196608) (884736) (65536) (32768) t_109 = true := combine_splitX2 (by decide) c_101 c_108
private def t_110 : TwoVarTree := .splitY2 t_92 t_109
private theorem c_110 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (196608) (884736) (65536) (32768) t_110 = true := combine_splitY2 (by decide) c_92 c_109
private def t_111 : TwoVarTree := .splitY3 t_71 t_110
private theorem c_111 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (196608) (851968) (65536) (65536) t_111 = true := combine_splitY3 (by decide) c_71 c_110
private def t_112 : TwoVarTree := .splitX3 t_34 t_111
private theorem c_112 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (131072) (851968) (131072) (65536) t_112 = true := combine_splitX3 (by decide) c_34 c_111

def s3_tree_133 : TwoVarTree := t_112
theorem s3_cert_133 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (131072) (851968) (131072) (65536) s3_tree_133 = true := c_112

end DualSmale
