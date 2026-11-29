import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip))) .skip) .skip))) .skip) .skip))
private theorem c_0 : checkTwoVarTree true (262144) (655360) (262144) (131072) (655360) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip))) .skip) .skip))
private theorem c_1 : checkTwoVarTree true (131072) (851968) (131072) (65536) (589824) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_2 : checkTwoVarTree true (65536) (983040) (65536) (65536) (557056) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_3 : checkTwoVarTree true (65536) (983040) (65536) (65536) (557056) (835584) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (65536) (983040) (65536) (65536) (557056) (819200) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_5 : checkTwoVarTree true (65536) (983040) (65536) (65536) (622592) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (65536) (983040) (65536) (65536) (589824) (819200) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_7 : checkTwoVarTree true (196608) (950272) (65536) (32768) (557056) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_8 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (557056) (802816) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (196608) (983040) (65536) (65536) (557056) (802816) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_10 : checkTwoVarTree true (196608) (983040) (65536) (65536) (557056) (835584) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (196608) (983040) (65536) (65536) (557056) (819200) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_12 : checkTwoVarTree true (196608) (983040) (65536) (65536) (622592) (802816) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_13 : checkTwoVarTree true (196608) (983040) (65536) (65536) (622592) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (196608) (983040) (65536) (65536) (622592) (819200) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (196608) (983040) (65536) (65536) (589824) (819200) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX2 t_6 t_15
private theorem c_16 : checkTwoVarTree true (131072) (983040) (131072) (65536) (589824) (819200) (65536) (32768) t_16 = true := combine_splitX2 (by decide) c_6 c_15
private def t_17 : TwoVarTree := .splitY2 t_1 t_16
private theorem c_17 : checkTwoVarTree true (131072) (917504) (131072) (131072) (589824) (819200) (65536) (32768) t_17 = true := combine_splitY2 (by decide) c_1 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (131072) (851968) (131072) (65536) (589824) (884736) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) .skip))
private theorem c_19 : checkTwoVarTree true (65536) (983040) (65536) (65536) (589824) (884736) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_20 : checkTwoVarTree true (196608) (983040) (65536) (65536) (557056) (868352) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_21 : checkTwoVarTree true (196608) (983040) (65536) (65536) (557056) (901120) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (196608) (983040) (65536) (65536) (557056) (884736) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip))) .skip)
private theorem c_23 : checkTwoVarTree true (196608) (983040) (65536) (65536) (622592) (884736) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (196608) (983040) (65536) (65536) (589824) (884736) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitX2 t_19 t_24
private theorem c_25 : checkTwoVarTree true (131072) (983040) (131072) (65536) (589824) (884736) (65536) (32768) t_25 = true := combine_splitX2 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .splitY2 t_18 t_25
private theorem c_26 : checkTwoVarTree true (131072) (917504) (131072) (131072) (589824) (884736) (65536) (32768) t_26 = true := combine_splitY2 (by decide) c_18 c_25
private def t_27 : TwoVarTree := .splitY3 t_17 t_26
private theorem c_27 : checkTwoVarTree true (131072) (917504) (131072) (131072) (589824) (851968) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_17 c_26
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) .skip) .skip))) .skip)
private theorem c_28 : checkTwoVarTree true (131072) (917504) (131072) (131072) (720896) (851968) (65536) (65536) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (131072) (917504) (131072) (131072) (655360) (851968) (131072) (65536) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 5)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_30 : checkTwoVarTree true (327680) (851968) (65536) (65536) (557056) (819200) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip))) .skip)
private theorem c_31 : checkTwoVarTree true (327680) (851968) (65536) (65536) (622592) (819200) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (327680) (851968) (65536) (65536) (589824) (819200) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) .skip)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_33 : checkTwoVarTree true (458752) (819200) (65536) (32768) (557056) (802816) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_34 : checkTwoVarTree true (425984) (884736) (32768) (32768) (557056) (802816) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨7,13⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5)))
private theorem c_35 : checkTwoVarTree true (491520) (884736) (32768) (32768) (557056) (802816) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (458752) (884736) (65536) (32768) (557056) (802816) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (458752) (851968) (65536) (65536) (557056) (802816) (32768) (16384) t_37 = true := combine_splitY2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) .skip)))
private theorem c_38 : checkTwoVarTree true (458752) (819200) (65536) (32768) (557056) (835584) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_39 : checkTwoVarTree true (458752) (884736) (65536) (32768) (557056) (835584) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (458752) (851968) (65536) (65536) (557056) (835584) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY3 t_37 t_40
private theorem c_41 : checkTwoVarTree true (458752) (851968) (65536) (65536) (557056) (819200) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_42 : checkTwoVarTree true (458752) (819200) (65536) (32768) (622592) (802816) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_43 : checkTwoVarTree true (458752) (884736) (65536) (32768) (622592) (802816) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (802816) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_45 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (835584) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (819200) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX3 t_41 t_46
private theorem c_47 : checkTwoVarTree true (458752) (851968) (65536) (65536) (589824) (819200) (65536) (32768) t_47 = true := combine_splitX3 (by decide) c_41 c_46
private def t_48 : TwoVarTree := .splitX2 t_32 t_47
private theorem c_48 : checkTwoVarTree true (393216) (851968) (131072) (65536) (589824) (819200) (65536) (32768) t_48 = true := combine_splitX2 (by decide) c_32 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (327680) (950272) (65536) (32768) (557056) (802816) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leafQ3 3) .skip) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨1,3⟩ ⟨64,6⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨0,0⟩ ⟨200,28⟩ ⟨3,2⟩ 3)) .skip))
private theorem c_50 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (557056) (802816) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (802816) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_52 : checkTwoVarTree true (327680) (950272) (65536) (32768) (557056) (835584) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 3)) (.splitX3 (.splitY2 (.leafQ3 3) .skip) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_53 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (557056) (835584) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (835584) (32768) (16384) t_54 = true := combine_splitY2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := .splitY3 t_51 t_54
private theorem c_55 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (819200) (32768) (32768) t_55 = true := combine_splitY3 (by decide) c_51 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_56 : checkTwoVarTree true (327680) (950272) (65536) (32768) (622592) (802816) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_57 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (622592) (802816) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (802816) (32768) (16384) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_59 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (835584) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (819200) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX3 t_55 t_60
private theorem c_61 : checkTwoVarTree true (327680) (983040) (65536) (65536) (589824) (819200) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_55 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨7,16⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leafQ3 3)) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leafQ3 2) (.leaf ⟨3,7⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.leafQ3 3))) (.splitY2 (.splitX3 (.leaf ⟨7,13⟩ ⟨160,0⟩ ⟨0,0⟩ 1) (.leaf ⟨7,12⟩ ⟨144,0⟩ ⟨0,0⟩ 2)) .skip))
private theorem c_62 : checkTwoVarTree true (458752) (950272) (65536) (32768) (557056) (802816) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY2 (.leaf ⟨7,13⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 3))))
private theorem c_63 : checkTwoVarTree true (458752) (950272) (65536) (32768) (557056) (835584) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (458752) (950272) (65536) (32768) (557056) (819200) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .skip
private theorem c_65 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (557056) (819200) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (458752) (983040) (65536) (65536) (557056) (819200) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 5)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))) .skip)
private theorem c_67 : checkTwoVarTree true (458752) (983040) (65536) (65536) (622592) (802816) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))) .skip)
private theorem c_68 : checkTwoVarTree true (458752) (983040) (65536) (65536) (622592) (835584) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (458752) (983040) (65536) (65536) (622592) (819200) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX3 t_66 t_69
private theorem c_70 : checkTwoVarTree true (458752) (983040) (65536) (65536) (589824) (819200) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_66 c_69
private def t_71 : TwoVarTree := .splitX2 t_61 t_70
private theorem c_71 : checkTwoVarTree true (393216) (983040) (131072) (65536) (589824) (819200) (65536) (32768) t_71 = true := combine_splitX2 (by decide) c_61 c_70
private def t_72 : TwoVarTree := .splitY2 t_48 t_71
private theorem c_72 : checkTwoVarTree true (393216) (917504) (131072) (131072) (589824) (819200) (65536) (32768) t_72 = true := combine_splitY2 (by decide) c_48 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (327680) (851968) (65536) (65536) (589824) (884736) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_74 : checkTwoVarTree true (458752) (851968) (65536) (65536) (557056) (884736) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip))) .skip)
private theorem c_75 : checkTwoVarTree true (458752) (851968) (65536) (65536) (622592) (884736) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (458752) (851968) (65536) (65536) (589824) (884736) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitX2 t_73 t_76
private theorem c_77 : checkTwoVarTree true (393216) (851968) (131072) (65536) (589824) (884736) (65536) (32768) t_77 = true := combine_splitX2 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_78 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (868352) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_79 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (901120) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY3 t_78 t_79
private theorem c_80 : checkTwoVarTree true (327680) (983040) (65536) (65536) (557056) (884736) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))) .skip)
private theorem c_81 : checkTwoVarTree true (327680) (983040) (65536) (65536) (622592) (884736) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (327680) (983040) (65536) (65536) (589824) (884736) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))) .skip)
private theorem c_83 : checkTwoVarTree true (458752) (983040) (65536) (65536) (557056) (868352) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip)
private theorem c_84 : checkTwoVarTree true (458752) (983040) (65536) (65536) (557056) (901120) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitY3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (458752) (983040) (65536) (65536) (557056) (884736) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 3) .skip)) .skip) .skip)
private theorem c_86 : checkTwoVarTree true (458752) (983040) (65536) (65536) (622592) (884736) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (458752) (983040) (65536) (65536) (589824) (884736) (65536) (32768) t_87 = true := combine_splitX3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX2 t_82 t_87
private theorem c_88 : checkTwoVarTree true (393216) (983040) (131072) (65536) (589824) (884736) (65536) (32768) t_88 = true := combine_splitX2 (by decide) c_82 c_87
private def t_89 : TwoVarTree := .splitY2 t_77 t_88
private theorem c_89 : checkTwoVarTree true (393216) (917504) (131072) (131072) (589824) (884736) (65536) (32768) t_89 = true := combine_splitY2 (by decide) c_77 c_88
private def t_90 : TwoVarTree := .splitY3 t_72 t_89
private theorem c_90 : checkTwoVarTree true (393216) (917504) (131072) (131072) (589824) (851968) (65536) (65536) t_90 = true := combine_splitY3 (by decide) c_72 c_89
private def t_91 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 4) (.leafQ3 2)))) .skip) .skip))
private theorem c_91 : checkTwoVarTree true (393216) (851968) (131072) (65536) (720896) (819200) (65536) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) .skip) .skip)
private theorem c_92 : checkTwoVarTree true (327680) (983040) (65536) (65536) (720896) (819200) (65536) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))) .skip) .skip) .skip)
private theorem c_93 : checkTwoVarTree true (458752) (983040) (65536) (65536) (720896) (819200) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (393216) (983040) (131072) (65536) (720896) (819200) (65536) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY2 t_91 t_94
private theorem c_95 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (819200) (65536) (32768) t_95 = true := combine_splitY2 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (884736) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (851968) (65536) (65536) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_90 t_97
private theorem c_98 : checkTwoVarTree true (393216) (917504) (131072) (131072) (655360) (851968) (131072) (65536) t_98 = true := combine_splitX3 (by decide) c_90 c_97
private def t_99 : TwoVarTree := .splitX2 t_29 t_98
private theorem c_99 : checkTwoVarTree true (262144) (917504) (262144) (131072) (655360) (851968) (131072) (65536) t_99 = true := combine_splitX2 (by decide) c_29 c_98
private def t_100 : TwoVarTree := .splitY2 t_0 t_99
private theorem c_100 : checkTwoVarTree true (262144) (786432) (262144) (262144) (655360) (851968) (131072) (65536) t_100 = true := combine_splitY2 (by decide) c_0 c_99
private def t_101 : TwoVarTree := .skip
private theorem c_101 : checkTwoVarTree true (262144) (786432) (262144) (262144) (655360) (983040) (131072) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (262144) (786432) (262144) (262144) (655360) (917504) (131072) (131072) t_102 = true := combine_splitY3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .skip
private theorem c_103 : checkTwoVarTree true (262144) (786432) (262144) (262144) (917504) (917504) (131072) (131072) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (262144) (786432) (262144) (262144) (786432) (917504) (262144) (131072) t_104 = true := combine_splitX3 (by decide) c_102 c_103

def s3_tree_383 : TwoVarTree := t_104
theorem s3_cert_383 : checkTwoVarTree true (262144) (786432) (262144) (262144) (786432) (917504) (262144) (131072) s3_tree_383 = true := c_104

end DualSmale
