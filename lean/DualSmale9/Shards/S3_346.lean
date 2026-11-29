import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (262144) (655360) (262144) (131072) (393216) (983040) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))) .skip) .skip))
private theorem c_1 : checkTwoVarTree true (131072) (851968) (131072) (65536) (327680) (950272) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_2 : checkTwoVarTree true (65536) (983040) (65536) (65536) (294912) (933888) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_3 : checkTwoVarTree true (65536) (983040) (65536) (65536) (294912) (966656) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (65536) (983040) (65536) (65536) (294912) (950272) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_5 : checkTwoVarTree true (65536) (983040) (65536) (65536) (360448) (950272) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (65536) (983040) (65536) (65536) (327680) (950272) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_7 : checkTwoVarTree true (196608) (983040) (65536) (65536) (294912) (933888) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 6) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_8 : checkTwoVarTree true (196608) (983040) (65536) (65536) (294912) (966656) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (196608) (983040) (65536) (65536) (294912) (950272) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_10 : checkTwoVarTree true (196608) (983040) (65536) (65536) (360448) (933888) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_11 : checkTwoVarTree true (196608) (983040) (65536) (65536) (360448) (966656) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY3 t_10 t_11
private theorem c_12 : checkTwoVarTree true (196608) (983040) (65536) (65536) (360448) (950272) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (196608) (983040) (65536) (65536) (327680) (950272) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX2 t_6 t_13
private theorem c_14 : checkTwoVarTree true (131072) (983040) (131072) (65536) (327680) (950272) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_6 c_13
private def t_15 : TwoVarTree := .splitY2 t_1 t_14
private theorem c_15 : checkTwoVarTree true (131072) (917504) (131072) (131072) (327680) (950272) (65536) (32768) t_15 = true := combine_splitY2 (by decide) c_1 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (131072) (851968) (131072) (65536) (327680) (1015808) (65536) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) .skip))
private theorem c_17 : checkTwoVarTree true (65536) (983040) (65536) (65536) (327680) (1015808) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4))) .skip))
private theorem c_18 : checkTwoVarTree true (196608) (983040) (65536) (65536) (327680) (1015808) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (131072) (983040) (131072) (65536) (327680) (1015808) (65536) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_16 t_19
private theorem c_20 : checkTwoVarTree true (131072) (917504) (131072) (131072) (327680) (1015808) (65536) (32768) t_20 = true := combine_splitY2 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .splitY3 t_15 t_20
private theorem c_21 : checkTwoVarTree true (131072) (917504) (131072) (131072) (327680) (983040) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_15 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree true (131072) (851968) (131072) (65536) (458752) (950272) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) .skip))
private theorem c_23 : checkTwoVarTree true (65536) (983040) (65536) (65536) (458752) (950272) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_24 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (933888) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_25 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (966656) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (196608) (983040) (65536) (65536) (425984) (950272) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip)
private theorem c_27 : checkTwoVarTree true (196608) (983040) (65536) (65536) (491520) (950272) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (196608) (983040) (65536) (65536) (458752) (950272) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_23 t_28
private theorem c_29 : checkTwoVarTree true (131072) (983040) (131072) (65536) (458752) (950272) (65536) (32768) t_29 = true := combine_splitX2 (by decide) c_23 c_28
private def t_30 : TwoVarTree := .splitY2 t_22 t_29
private theorem c_30 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (950272) (65536) (32768) t_30 = true := combine_splitY2 (by decide) c_22 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (1015808) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (131072) (917504) (131072) (131072) (458752) (983040) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitX3 t_21 t_32
private theorem c_33 : checkTwoVarTree true (131072) (917504) (131072) (131072) (393216) (983040) (131072) (65536) t_33 = true := combine_splitX3 (by decide) c_21 c_32
private def t_34 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_34 : checkTwoVarTree true (327680) (851968) (65536) (65536) (294912) (950272) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip)
private theorem c_35 : checkTwoVarTree true (327680) (851968) (65536) (65536) (360448) (950272) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (327680) (851968) (65536) (65536) (327680) (950272) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 2)) .skip))
private theorem c_37 : checkTwoVarTree true (425984) (819200) (32768) (32768) (294912) (933888) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,8⟩ ⟨48,0⟩ ⟨51,-15⟩ 5) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨6,8⟩ ⟨52,-1⟩ ⟨54,-16⟩ 4) (.splitY2 .skip (.leaf ⟨7,14⟩ ⟨88,8⟩ ⟨103,-18⟩ 3))) (.splitY3 (.leaf ⟨8,13⟩ ⟨64,2⟩ ⟨107,-25⟩ 4) (.leaf ⟨3,23⟩ ⟨99,39⟩ ⟨144,16⟩ 4)))) (.splitX2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨15,-4⟩ 2)))
private theorem c_38 : checkTwoVarTree true (491520) (819200) (32768) (32768) (278528) (925696) (16384) (8192) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨52,0⟩ ⟨27,-8⟩ 4)) .skip) .skip)) (.splitX2 (.leafQ3 5) (.splitX3 (.leaf ⟨8,13⟩ ⟨72,0⟩ ⟨123,-34⟩ 4) (.leafQ3 3))))
private theorem c_39 : checkTwoVarTree true (491520) (819200) (32768) (32768) (278528) (942080) (16384) (8192) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (491520) (819200) (32768) (32768) (278528) (933888) (16384) (16384) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 5)) (.leafQ3 3))) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 4)))
private theorem c_41 : checkTwoVarTree true (491520) (819200) (32768) (32768) (311296) (933888) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (491520) (819200) (32768) (32768) (294912) (933888) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_37 t_42
private theorem c_43 : checkTwoVarTree true (458752) (819200) (65536) (32768) (294912) (933888) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_37 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 6)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_44 : checkTwoVarTree true (458752) (884736) (65536) (32768) (294912) (933888) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (458752) (851968) (65536) (65536) (294912) (933888) (32768) (16384) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨3,17⟩ ⟨91,36⟩ ⟨144,16⟩ 3) (.leaf ⟨8,13⟩ ⟨104,-4⟩ ⟨122,-41⟩ 4)) (.leafQ3 4)))) .skip) (.splitY3 (.splitY2 .skip (.leafQ3 6)) .skip)))
private theorem c_46 : checkTwoVarTree true (458752) (819200) (65536) (32768) (294912) (966656) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.leafQ3 2))) (.leafQ3 4)))
private theorem c_47 : checkTwoVarTree true (458752) (884736) (65536) (32768) (294912) (966656) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY2 t_46 t_47
private theorem c_48 : checkTwoVarTree true (458752) (851968) (65536) (65536) (294912) (966656) (32768) (16384) t_48 = true := combine_splitY2 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (458752) (851968) (65536) (65536) (294912) (950272) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 6) (.splitY2 .skip (.leafQ3 2))) (.leafQ3 4))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4))))
private theorem c_50 : checkTwoVarTree true (458752) (851968) (65536) (65536) (360448) (933888) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_51 : checkTwoVarTree true (458752) (851968) (65536) (65536) (360448) (966656) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (458752) (851968) (65536) (65536) (360448) (950272) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (458752) (851968) (65536) (65536) (327680) (950272) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitX2 t_36 t_53
private theorem c_54 : checkTwoVarTree true (393216) (851968) (131072) (65536) (327680) (950272) (65536) (32768) t_54 = true := combine_splitX2 (by decide) c_36 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨3,-1⟩ 3)))
private theorem c_55 : checkTwoVarTree true (327680) (983040) (65536) (65536) (294912) (933888) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_56 : checkTwoVarTree true (327680) (983040) (65536) (65536) (294912) (966656) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (327680) (983040) (65536) (65536) (294912) (950272) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip)))
private theorem c_58 : checkTwoVarTree true (327680) (983040) (65536) (65536) (360448) (933888) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_59 : checkTwoVarTree true (327680) (983040) (65536) (65536) (360448) (966656) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (327680) (983040) (65536) (65536) (360448) (950272) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_57 t_60
private theorem c_61 : checkTwoVarTree true (327680) (983040) (65536) (65536) (327680) (950272) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨200,-24⟩ ⟨5,-2⟩ 2) (.leafQ3 2)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitY2 (.leaf ⟨0,0⟩ ⟨200,-20⟩ ⟨3,-1⟩ 2) .skip))
private theorem c_62 : checkTwoVarTree true (458752) (950272) (65536) (32768) (294912) (933888) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_63 : checkTwoVarTree true (458752) (950272) (65536) (32768) (294912) (966656) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (458752) (950272) (65536) (32768) (294912) (950272) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .skip
private theorem c_65 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (294912) (950272) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (458752) (983040) (65536) (65536) (294912) (950272) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.splitY2 (.leafQ3 3) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨3,-1⟩ 2) (.leafQ3 2)))) .skip)
private theorem c_67 : checkTwoVarTree true (458752) (983040) (65536) (65536) (360448) (933888) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip)
private theorem c_68 : checkTwoVarTree true (458752) (983040) (65536) (65536) (360448) (966656) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (458752) (983040) (65536) (65536) (360448) (950272) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX3 t_66 t_69
private theorem c_70 : checkTwoVarTree true (458752) (983040) (65536) (65536) (327680) (950272) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX2 t_61 t_70
private theorem c_71 : checkTwoVarTree true (393216) (983040) (131072) (65536) (327680) (950272) (65536) (32768) t_71 = true := combine_splitX2 (by decide) c_61 c_70
private def t_72 : TwoVarTree := .splitY2 t_54 t_71
private theorem c_72 : checkTwoVarTree true (393216) (917504) (131072) (131072) (327680) (950272) (65536) (32768) t_72 = true := combine_splitY2 (by decide) c_54 c_71
private def t_73 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 5) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.leafQ3 3)) (.splitY2 .skip (.leafQ3 3))) (.leafQ3 8)))) .skip) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2)))) .skip)))
private theorem c_73 : checkTwoVarTree true (393216) (851968) (131072) (65536) (327680) (1015808) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip)
private theorem c_74 : checkTwoVarTree true (327680) (983040) (65536) (65536) (294912) (1015808) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip)
private theorem c_75 : checkTwoVarTree true (327680) (983040) (65536) (65536) (360448) (1015808) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (327680) (983040) (65536) (65536) (327680) (1015808) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip) .skip))
private theorem c_77 : checkTwoVarTree true (458752) (983040) (65536) (65536) (327680) (1015808) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (393216) (983040) (131072) (65536) (327680) (1015808) (65536) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (393216) (917504) (131072) (131072) (327680) (1015808) (65536) (32768) t_79 = true := combine_splitY2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitY3 t_72 t_79
private theorem c_80 : checkTwoVarTree true (393216) (917504) (131072) (131072) (327680) (983040) (65536) (65536) t_80 = true := combine_splitY3 (by decide) c_72 c_79
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))) .skip) .skip)
private theorem c_81 : checkTwoVarTree true (327680) (851968) (65536) (65536) (458752) (950272) (65536) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_82 : checkTwoVarTree true (458752) (851968) (65536) (65536) (425984) (950272) (32768) (32768) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip)
private theorem c_83 : checkTwoVarTree true (458752) (851968) (65536) (65536) (491520) (950272) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (458752) (851968) (65536) (65536) (458752) (950272) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := .splitX2 t_81 t_84
private theorem c_85 : checkTwoVarTree true (393216) (851968) (131072) (65536) (458752) (950272) (65536) (32768) t_85 = true := combine_splitX2 (by decide) c_81 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_86 : checkTwoVarTree true (327680) (983040) (65536) (65536) (425984) (933888) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_87 : checkTwoVarTree true (327680) (983040) (65536) (65536) (425984) (966656) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (327680) (983040) (65536) (65536) (425984) (950272) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip)
private theorem c_89 : checkTwoVarTree true (327680) (983040) (65536) (65536) (491520) (950272) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX3 t_88 t_89
private theorem c_90 : checkTwoVarTree true (327680) (983040) (65536) (65536) (458752) (950272) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4))) .skip)
private theorem c_91 : checkTwoVarTree true (458752) (983040) (65536) (65536) (425984) (933888) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip)
private theorem c_92 : checkTwoVarTree true (458752) (983040) (65536) (65536) (425984) (966656) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitY3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (458752) (983040) (65536) (65536) (425984) (950272) (32768) (32768) t_93 = true := combine_splitY3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip) .skip)
private theorem c_94 : checkTwoVarTree true (458752) (983040) (65536) (65536) (491520) (950272) (32768) (32768) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (458752) (983040) (65536) (65536) (458752) (950272) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .splitX2 t_90 t_95
private theorem c_96 : checkTwoVarTree true (393216) (983040) (131072) (65536) (458752) (950272) (65536) (32768) t_96 = true := combine_splitX2 (by decide) c_90 c_95
private def t_97 : TwoVarTree := .splitY2 t_85 t_96
private theorem c_97 : checkTwoVarTree true (393216) (917504) (131072) (131072) (458752) (950272) (65536) (32768) t_97 = true := combine_splitY2 (by decide) c_85 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (393216) (917504) (131072) (131072) (458752) (1015808) (65536) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (393216) (917504) (131072) (131072) (458752) (983040) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX3 t_80 t_99
private theorem c_100 : checkTwoVarTree true (393216) (917504) (131072) (131072) (393216) (983040) (131072) (65536) t_100 = true := combine_splitX3 (by decide) c_80 c_99
private def t_101 : TwoVarTree := .splitX2 t_33 t_100
private theorem c_101 : checkTwoVarTree true (262144) (917504) (262144) (131072) (393216) (983040) (131072) (65536) t_101 = true := combine_splitX2 (by decide) c_33 c_100
private def t_102 : TwoVarTree := .splitY2 t_0 t_101
private theorem c_102 : checkTwoVarTree true (262144) (786432) (262144) (262144) (393216) (983040) (131072) (65536) t_102 = true := combine_splitY2 (by decide) c_0 c_101

def s3_tree_346 : TwoVarTree := t_102
theorem s3_cert_346 : checkTwoVarTree true (262144) (786432) (262144) (262144) (393216) (983040) (131072) (65536) s3_tree_346 = true := c_102

end DualSmale
