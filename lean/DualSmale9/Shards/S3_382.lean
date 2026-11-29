import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨120,-18⟩ ⟨0,0⟩ ⟨84,-85⟩ 2) .skip))) .skip) .skip))) .skip) .skip))
private theorem c_0 : checkTwoVarTree true (262144) (655360) (262144) (131072) (917504) (589824) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip))) .skip) .skip))
private theorem c_1 : checkTwoVarTree true (131072) (851968) (131072) (65536) (851968) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_2 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (540672) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_3 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (573440) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (557056) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_5 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (557056) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (65536) (983040) (65536) (65536) (851968) (557056) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2)))
private theorem c_7 : checkTwoVarTree true (196608) (950272) (65536) (32768) (819200) (540672) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)))
private theorem c_8 : checkTwoVarTree true (196608) (1015808) (65536) (32768) (819200) (540672) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (540672) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_10 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (573440) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (557056) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_12 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (540672) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_13 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (573440) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (557056) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (196608) (983040) (65536) (65536) (851968) (557056) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitX2 t_6 t_15
private theorem c_16 : checkTwoVarTree true (131072) (983040) (131072) (65536) (851968) (557056) (65536) (32768) t_16 = true := combine_splitX2 (by decide) c_6 c_15
private def t_17 : TwoVarTree := .splitY2 t_1 t_16
private theorem c_17 : checkTwoVarTree true (131072) (917504) (131072) (131072) (851968) (557056) (65536) (32768) t_17 = true := combine_splitY2 (by decide) c_1 c_16
private def t_18 : TwoVarTree := .skip
private theorem c_18 : checkTwoVarTree true (131072) (851968) (131072) (65536) (851968) (622592) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 1)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_19 : checkTwoVarTree true (65536) (983040) (65536) (65536) (819200) (622592) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) .skip)
private theorem c_20 : checkTwoVarTree true (65536) (983040) (65536) (65536) (884736) (622592) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (65536) (983040) (65536) (65536) (851968) (622592) (65536) (32768) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_22 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (606208) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_23 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (638976) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (196608) (983040) (65536) (65536) (819200) (622592) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip))) .skip)
private theorem c_25 : checkTwoVarTree true (196608) (983040) (65536) (65536) (884736) (622592) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (196608) (983040) (65536) (65536) (851968) (622592) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (131072) (983040) (131072) (65536) (851968) (622592) (65536) (32768) t_27 = true := combine_splitX2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY2 t_18 t_27
private theorem c_28 : checkTwoVarTree true (131072) (917504) (131072) (131072) (851968) (622592) (65536) (32768) t_28 = true := combine_splitY2 (by decide) c_18 c_27
private def t_29 : TwoVarTree := .splitY3 t_17 t_28
private theorem c_29 : checkTwoVarTree true (131072) (917504) (131072) (131072) (851968) (589824) (65536) (65536) t_29 = true := combine_splitY3 (by decide) c_17 c_28
private def t_30 : TwoVarTree := .skip
private theorem c_30 : checkTwoVarTree true (131072) (917504) (131072) (131072) (983040) (589824) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (131072) (917504) (131072) (131072) (917504) (589824) (131072) (65536) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 8) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_32 : checkTwoVarTree true (327680) (851968) (65536) (65536) (819200) (540672) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_33 : checkTwoVarTree true (327680) (851968) (65536) (65536) (819200) (573440) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (327680) (851968) (65536) (65536) (819200) (557056) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .skip
private theorem c_35 : checkTwoVarTree true (327680) (851968) (65536) (65536) (884736) (557056) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (327680) (851968) (65536) (65536) (851968) (557056) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨74,57⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨22,13⟩ ⟨0,0⟩ ⟨42,-4⟩ 2)) .skip) (.splitX3 (.splitY3 (.leaf ⟨74,57⟩ ⟨0,0⟩ ⟨112,2⟩ 2) (.leaf ⟨37,25⟩ ⟨0,0⟩ ⟨64,-2⟩ 3)) (.splitY3 (.leaf ⟨77,53⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨23,15⟩ ⟨0,0⟩ ⟨64,0⟩ 3))))
private theorem c_37 : checkTwoVarTree true (458752) (819200) (65536) (32768) (819200) (540672) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨44,31⟩ ⟨0,0⟩ ⟨102,0⟩ 3) (.leaf ⟨22,17⟩ ⟨0,0⟩ ⟨60,2⟩ 6)) (.splitY3 (.leafQ3 6) (.leafQ3 3)))
private theorem c_38 : checkTwoVarTree true (425984) (884736) (32768) (32768) (819200) (540672) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨47,85⟩ ⟨130,0⟩ ⟨9,4⟩ 3))) (.leaf ⟨22,15⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitY3 (.leaf ⟨46,29⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_39 : checkTwoVarTree true (491520) (884736) (32768) (32768) (819200) (540672) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (458752) (884736) (65536) (32768) (819200) (540672) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := .splitY2 t_37 t_40
private theorem c_41 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (540672) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_37 c_40
private def t_42 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨60,47⟩ ⟨0,0⟩ ⟨128,8⟩ 5) (.leaf ⟨11,8⟩ ⟨0,0⟩ ⟨32,0⟩ 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_42 : checkTwoVarTree true (458752) (819200) (65536) (32768) (819200) (573440) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_43 : checkTwoVarTree true (425984) (884736) (32768) (32768) (819200) (573440) (32768) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨44,35⟩ ⟨0,0⟩ ⟨112,4⟩ 3) (.leaf ⟨44,31⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2)))) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5)))
private theorem c_44 : checkTwoVarTree true (491520) (884736) (32768) (32768) (819200) (573440) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (458752) (884736) (65536) (32768) (819200) (573440) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitY2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (573440) (32768) (16384) t_46 = true := combine_splitY2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitY3 t_41 t_46
private theorem c_47 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (557056) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_41 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 3) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_48 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (540672) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))))
private theorem c_49 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (573440) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (557056) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (458752) (851968) (65536) (65536) (851968) (557056) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX2 t_36 t_51
private theorem c_52 : checkTwoVarTree true (393216) (851968) (131072) (65536) (851968) (557056) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_36 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3))
private theorem c_53 : checkTwoVarTree true (294912) (950272) (32768) (32768) (819200) (540672) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 2))) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_54 : checkTwoVarTree true (360448) (950272) (32768) (32768) (819200) (540672) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (327680) (950272) (65536) (32768) (819200) (540672) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_56 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (819200) (540672) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (540672) (32768) (16384) t_57 = true := combine_splitY2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 6)))
private theorem c_58 : checkTwoVarTree true (327680) (950272) (65536) (32768) (819200) (573440) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 4)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_59 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (819200) (573440) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (573440) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY3 t_57 t_60
private theorem c_61 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (557056) (32768) (32768) t_61 = true := combine_splitY3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_62 : checkTwoVarTree true (327680) (950272) (65536) (32768) (884736) (540672) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)))
private theorem c_63 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (884736) (540672) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (540672) (32768) (16384) t_64 = true := combine_splitY2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_65 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (573440) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (557056) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_61 t_66
private theorem c_67 : checkTwoVarTree true (327680) (983040) (65536) (65536) (851968) (557056) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_61 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨44,29⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_68 : checkTwoVarTree true (425984) (950272) (32768) (32768) (802816) (540672) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_69 : checkTwoVarTree true (425984) (950272) (32768) (32768) (835584) (540672) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (425984) (950272) (32768) (32768) (819200) (540672) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨41,91⟩ ⟨132,-6⟩ ⟨52,28⟩ 4) (.leaf ⟨29,74⟩ ⟨132,4⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip)))
private theorem c_71 : checkTwoVarTree true (491520) (950272) (32768) (32768) (819200) (540672) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (458752) (950272) (65536) (32768) (819200) (540672) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (819200) (540672) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (540672) (32768) (16384) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_75 : checkTwoVarTree true (425984) (950272) (32768) (32768) (819200) (573440) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_76 : checkTwoVarTree true (491520) (950272) (32768) (32768) (819200) (573440) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree true (458752) (950272) (65536) (32768) (819200) (573440) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := .skip
private theorem c_78 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (819200) (573440) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (573440) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY3 t_74 t_79
private theorem c_80 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (557056) (32768) (32768) t_80 = true := combine_splitY3 (by decide) c_74 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))) .skip)
private theorem c_81 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (540672) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 4))) .skip)
private theorem c_82 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (573440) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (557056) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (458752) (983040) (65536) (65536) (851968) (557056) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitX2 t_67 t_84
private theorem c_85 : checkTwoVarTree true (393216) (983040) (131072) (65536) (851968) (557056) (65536) (32768) t_85 = true := combine_splitX2 (by decide) c_67 c_84
private def t_86 : TwoVarTree := .splitY2 t_52 t_85
private theorem c_86 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (557056) (65536) (32768) t_86 = true := combine_splitY2 (by decide) c_52 c_85
private def t_87 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip))) .skip) .skip)
private theorem c_87 : checkTwoVarTree true (327680) (851968) (65536) (65536) (851968) (622592) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 3)) .skip))
private theorem c_88 : checkTwoVarTree true (458752) (819200) (65536) (32768) (819200) (606208) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4))
private theorem c_89 : checkTwoVarTree true (425984) (884736) (32768) (32768) (819200) (606208) (32768) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_90 : checkTwoVarTree true (491520) (884736) (32768) (32768) (819200) (606208) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (458752) (884736) (65536) (32768) (819200) (606208) (32768) (16384) t_91 = true := combine_splitX2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY2 t_88 t_91
private theorem c_92 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (606208) (32768) (16384) t_92 = true := combine_splitY2 (by decide) c_88 c_91
private def t_93 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_93 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (638976) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (458752) (851968) (65536) (65536) (819200) (622592) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 4) .skip))) .skip)
private theorem c_95 : checkTwoVarTree true (458752) (851968) (65536) (65536) (884736) (622592) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (458752) (851968) (65536) (65536) (851968) (622592) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX2 t_87 t_96
private theorem c_97 : checkTwoVarTree true (393216) (851968) (131072) (65536) (851968) (622592) (65536) (32768) t_97 = true := combine_splitX2 (by decide) c_87 c_96
private def t_98 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_98 : checkTwoVarTree true (327680) (950272) (65536) (32768) (819200) (606208) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_99 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (819200) (606208) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (606208) (32768) (16384) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 8) (.leafQ3 2))))
private theorem c_101 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (638976) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (327680) (983040) (65536) (65536) (819200) (622592) (32768) (32768) t_102 = true := combine_splitY3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))) .skip)
private theorem c_103 : checkTwoVarTree true (327680) (983040) (65536) (65536) (884736) (622592) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (327680) (983040) (65536) (65536) (851968) (622592) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_105 : checkTwoVarTree true (425984) (950272) (32768) (32768) (819200) (606208) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 3)))
private theorem c_106 : checkTwoVarTree true (491520) (950272) (32768) (32768) (819200) (606208) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (458752) (950272) (65536) (32768) (819200) (606208) (32768) (16384) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .skip
private theorem c_108 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (819200) (606208) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (606208) (32768) (16384) t_109 = true := combine_splitY2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))) .skip)
private theorem c_110 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (638976) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitY3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (458752) (983040) (65536) (65536) (819200) (622592) (32768) (32768) t_111 = true := combine_splitY3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip)) .skip) .skip)
private theorem c_112 : checkTwoVarTree true (458752) (983040) (65536) (65536) (884736) (622592) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX3 t_111 t_112
private theorem c_113 : checkTwoVarTree true (458752) (983040) (65536) (65536) (851968) (622592) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX2 t_104 t_113
private theorem c_114 : checkTwoVarTree true (393216) (983040) (131072) (65536) (851968) (622592) (65536) (32768) t_114 = true := combine_splitX2 (by decide) c_104 c_113
private def t_115 : TwoVarTree := .splitY2 t_97 t_114
private theorem c_115 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (622592) (65536) (32768) t_115 = true := combine_splitY2 (by decide) c_97 c_114
private def t_116 : TwoVarTree := .splitY3 t_86 t_115
private theorem c_116 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (589824) (65536) (65536) t_116 = true := combine_splitY3 (by decide) c_86 c_115
private def t_117 : TwoVarTree := .skip
private theorem c_117 : checkTwoVarTree true (393216) (917504) (131072) (131072) (983040) (589824) (65536) (65536) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := .splitX3 t_116 t_117
private theorem c_118 : checkTwoVarTree true (393216) (917504) (131072) (131072) (917504) (589824) (131072) (65536) t_118 = true := combine_splitX3 (by decide) c_116 c_117
private def t_119 : TwoVarTree := .splitX2 t_31 t_118
private theorem c_119 : checkTwoVarTree true (262144) (917504) (262144) (131072) (917504) (589824) (131072) (65536) t_119 = true := combine_splitX2 (by decide) c_31 c_118
private def t_120 : TwoVarTree := .splitY2 t_0 t_119
private theorem c_120 : checkTwoVarTree true (262144) (786432) (262144) (262144) (917504) (589824) (131072) (65536) t_120 = true := combine_splitY2 (by decide) c_0 c_119
private def t_121 : TwoVarTree := .skip
private theorem c_121 : checkTwoVarTree true (262144) (655360) (262144) (131072) (917504) (720896) (131072) (65536) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2)))) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) .skip))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 4)))) .skip))) .skip) .skip)
private theorem c_122 : checkTwoVarTree true (131072) (917504) (131072) (131072) (917504) (720896) (131072) (65536) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) .skip))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leafQ3 3) .skip)))) .skip))
private theorem c_123 : checkTwoVarTree true (393216) (851968) (131072) (65536) (851968) (688128) (65536) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 3) .skip))) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)))) .skip)
private theorem c_124 : checkTwoVarTree true (327680) (983040) (65536) (65536) (851968) (688128) (65536) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) .skip) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) .skip)) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 4) .skip)) .skip)) .skip)
private theorem c_125 : checkTwoVarTree true (458752) (983040) (65536) (65536) (851968) (688128) (65536) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree true (393216) (983040) (131072) (65536) (851968) (688128) (65536) (32768) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY2 t_123 t_126
private theorem c_127 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (688128) (65536) (32768) t_127 = true := combine_splitY2 (by decide) c_123 c_126
private def t_128 : TwoVarTree := .skip
private theorem c_128 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (753664) (65536) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (393216) (917504) (131072) (131072) (851968) (720896) (65536) (65536) t_129 = true := combine_splitY3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .skip
private theorem c_130 : checkTwoVarTree true (393216) (917504) (131072) (131072) (983040) (720896) (65536) (65536) t_130 = true := by decide +kernel
private def t_131 : TwoVarTree := .splitX3 t_129 t_130
private theorem c_131 : checkTwoVarTree true (393216) (917504) (131072) (131072) (917504) (720896) (131072) (65536) t_131 = true := combine_splitX3 (by decide) c_129 c_130
private def t_132 : TwoVarTree := .splitX2 t_122 t_131
private theorem c_132 : checkTwoVarTree true (262144) (917504) (262144) (131072) (917504) (720896) (131072) (65536) t_132 = true := combine_splitX2 (by decide) c_122 c_131
private def t_133 : TwoVarTree := .splitY2 t_121 t_132
private theorem c_133 : checkTwoVarTree true (262144) (786432) (262144) (262144) (917504) (720896) (131072) (65536) t_133 = true := combine_splitY2 (by decide) c_121 c_132
private def t_134 : TwoVarTree := .splitY3 t_120 t_133
private theorem c_134 : checkTwoVarTree true (262144) (786432) (262144) (262144) (917504) (655360) (131072) (131072) t_134 = true := combine_splitY3 (by decide) c_120 c_133

def s3_tree_382 : TwoVarTree := t_134
theorem s3_cert_382 : checkTwoVarTree true (262144) (786432) (262144) (262144) (917504) (655360) (131072) (131072) s3_tree_382 = true := c_134

end DualSmale
