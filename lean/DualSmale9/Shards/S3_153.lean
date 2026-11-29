import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨55,-115⟩ 2)) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨49,-118⟩ 2) (.splitY3 (.leaf ⟨92,0⟩ ⟨-8,-13⟩ ⟨72,-155⟩ 6) (.leaf ⟨21,34⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,-117⟩ 2) (.splitY3 (.leaf ⟨17,35⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨11,17⟩ ⟨0,0⟩ ⟨64,0⟩ 3)))))
private theorem c_0 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (557056) (671744) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨14,29⟩ ⟨0,0⟩ ⟨96,-4⟩ 7) (.splitY2 .skip (.leaf ⟨4,9⟩ ⟨0,0⟩ ⟨32,0⟩ 4))) (.splitY3 (.leaf ⟨9,10⟩ ⟨-1,-1⟩ ⟨116,-16⟩ 4) .skip)) .skip)
private theorem c_1 : checkTwoVarTree true (-196608) (819200) (65536) (32768) (557056) (704512) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,9⟩ ⟨0,0⟩ ⟨32,0⟩ 6) (.leaf ⟨15,37⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨17,36⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_2 : checkTwoVarTree true (-196608) (884736) (65536) (32768) (557056) (704512) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (557056) (704512) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (557056) (688128) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨9,10⟩ ⟨0,-1⟩ ⟨92,-4⟩ 3) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 2))))
private theorem c_5 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (622592) (671744) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_6 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (622592) (704512) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (622592) (688128) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (589824) (688128) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨-5,-14⟩ ⟨0,0⟩ 2) (.leaf ⟨19,35⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨17,36⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leafQ3 4))) (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨19,35⟩ ⟨0,0⟩ ⟨144,-2⟩ 4)) (.splitY3 (.leafQ3 5) (.leafQ3 3)))))
private theorem c_9 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (557056) (671744) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨9,18⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leafQ3 3)) (.leafQ3 5)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))))
private theorem c_10 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (557056) (704512) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (557056) (688128) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))))
private theorem c_12 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (622592) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (589824) (688128) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (589824) (688128) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-26,-43⟩ ⟨0,0⟩ 3) (.leaf ⟨136,-8⟩ ⟨-29,-45⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨19,34⟩ ⟨9,-20⟩ ⟨38,0⟩ 2) (.leaf ⟨88,4⟩ ⟨-26,-43⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨22,33⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3)))
private theorem c_15 : checkTwoVarTree true (-229376) (950272) (32768) (32768) (557056) (671744) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨80,2⟩ ⟨-13,-27⟩ ⟨0,0⟩ 3) (.leafQ3 4)) (.leaf ⟨128,0⟩ ⟨-21,-45⟩ ⟨0,0⟩ 3)) (.splitY3 (.leafQ3 6) (.leafQ3 3)))
private theorem c_16 : checkTwoVarTree true (-163840) (950272) (32768) (32768) (557056) (671744) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (557056) (671744) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨-78,123⟩ ⟨112,8⟩ ⟨0,0⟩ 4) (.leaf ⟨112,10⟩ ⟨-55,-112⟩ ⟨0,0⟩ 7)) (.splitY3 (.splitY2 (.leaf ⟨112,2⟩ ⟨-39,-68⟩ ⟨0,0⟩ 5) (.leaf ⟨128,12⟩ ⟨-54,-113⟩ ⟨0,0⟩ 3)) (.leafQ3 5)))
private theorem c_18 : checkTwoVarTree true (-229376) (1015808) (32768) (32768) (557056) (671744) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨116,-16⟩ ⟨-53,-72⟩ ⟨0,0⟩ 4) (.leaf ⟨60,0⟩ ⟨-31,-58⟩ ⟨0,0⟩ 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_19 : checkTwoVarTree true (-163840) (1015808) (32768) (32768) (557056) (671744) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (557056) (671744) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (557056) (671744) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_22 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (557056) (704512) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leaf ⟨24,0⟩ ⟨-13,-24⟩ ⟨0,0⟩ 4)) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_23 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (557056) (704512) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY2 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (557056) (704512) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (557056) (688128) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_26 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (622592) (671744) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_27 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (622592) (671744) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (671744) (32768) (16384) t_28 = true := combine_splitY2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_29 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (704512) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (688128) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (589824) (688128) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leafQ3 3) (.leafQ3 2))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_32 : checkTwoVarTree true (-98304) (950272) (32768) (32768) (557056) (671744) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨-7,-25⟩ ⟨0,0⟩ 4) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_33 : checkTwoVarTree true (-32768) (950272) (32768) (32768) (557056) (671744) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (557056) (671744) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨112,-24⟩ ⟨-51,-75⟩ ⟨0,0⟩ 4) (.leaf ⟨-49,102⟩ ⟨128,16⟩ ⟨0,0⟩ 3)) (.leafQ3 5)) (.splitX3 (.splitY2 (.leaf ⟨72,-10⟩ ⟨-28,-59⟩ ⟨0,0⟩ 4) (.leaf ⟨-33,97⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.leafQ3 6)))
private theorem c_35 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (557056) (671744) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (671744) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.leafQ3 5) (.leafQ3 2)))
private theorem c_37 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (557056) (704512) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2)))
private theorem c_38 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (557056) (704512) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (704512) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (688128) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_41 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (671744) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_42 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (704512) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (688128) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (589824) (688128) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := .splitX2 t_31 t_44
private theorem c_45 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (589824) (688128) (65536) (32768) t_45 = true := combine_splitX2 (by decide) c_31 c_44
private def t_46 : TwoVarTree := .splitY2 t_14 t_45
private theorem c_46 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (688128) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_14 c_45
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨15,37⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.leafQ3 6) (.leafQ3 3))))
private theorem c_47 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (557056) (737280) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_48 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (557056) (770048) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (557056) (753664) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip))) .skip)
private theorem c_50 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (622592) (753664) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (589824) (753664) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)))) .skip)
private theorem c_52 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (589824) (753664) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX2 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (589824) (753664) (65536) (32768) t_53 = true := combine_splitX2 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_54 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (557056) (737280) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5)))
private theorem c_55 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (557056) (770048) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (557056) (753664) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_57 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (737280) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 2)))
private theorem c_58 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (770048) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY3 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (753664) (32768) (32768) t_59 = true := combine_splitY3 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitX3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (589824) (753664) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_61 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (737280) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_62 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (770048) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (753664) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 1))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_64 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (737280) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_65 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (770048) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY3 t_64 t_65
private theorem c_66 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (753664) (32768) (32768) t_66 = true := combine_splitY3 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX3 t_63 t_66
private theorem c_67 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (589824) (753664) (65536) (32768) t_67 = true := combine_splitX3 (by decide) c_63 c_66
private def t_68 : TwoVarTree := .splitX2 t_60 t_67
private theorem c_68 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (589824) (753664) (65536) (32768) t_68 = true := combine_splitX2 (by decide) c_60 c_67
private def t_69 : TwoVarTree := .splitY2 t_53 t_68
private theorem c_69 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (753664) (65536) (32768) t_69 = true := combine_splitY2 (by decide) c_53 c_68
private def t_70 : TwoVarTree := .splitY3 t_46 t_69
private theorem c_70 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (720896) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_46 c_69
private def t_71 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip))) .skip) (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip) .skip))
private theorem c_71 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (720896) (688128) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_72 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (671744) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 2)))
private theorem c_73 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (704512) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (688128) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_75 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (753664) (688128) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (720896) (688128) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_77 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (671744) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 6)))
private theorem c_78 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (704512) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitY3 t_77 t_78
private theorem c_79 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (688128) (32768) (32768) t_79 = true := combine_splitY3 (by decide) c_77 c_78
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_80 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (688128) (32768) (32768) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (720896) (688128) (65536) (32768) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_76 t_81
private theorem c_82 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (720896) (688128) (65536) (32768) t_82 = true := combine_splitX2 (by decide) c_76 c_81
private def t_83 : TwoVarTree := .splitY2 t_71 t_82
private theorem c_83 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (688128) (65536) (32768) t_83 = true := combine_splitY2 (by decide) c_71 c_82
private def t_84 : TwoVarTree := .skip
private theorem c_84 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (720896) (753664) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.splitY2 .skip (.leafQ3 2))))
private theorem c_85 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (720896) (753664) (65536) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_86 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (753664) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3)))
private theorem c_87 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (753664) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (720896) (753664) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (720896) (753664) (65536) (32768) t_89 = true := combine_splitX2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := .splitY2 t_84 t_89
private theorem c_90 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (753664) (65536) (32768) t_90 = true := combine_splitY2 (by decide) c_84 c_89
private def t_91 : TwoVarTree := .splitY3 t_83 t_90
private theorem c_91 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (720896) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_83 c_90
private def t_92 : TwoVarTree := .splitX3 t_70 t_91
private theorem c_92 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (655360) (720896) (131072) (65536) t_92 = true := combine_splitX3 (by decide) c_70 c_91

def s3_tree_153 : TwoVarTree := t_92
theorem s3_cert_153 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (655360) (720896) (131072) (65536) s3_tree_153 = true := c_92

end DualSmale
