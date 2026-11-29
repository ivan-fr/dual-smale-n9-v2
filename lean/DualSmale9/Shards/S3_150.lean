import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨208,4⟩ ⟨0,0⟩ ⟨2,-3⟩ 4) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 8))))
private theorem c_0 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (557056) (622592) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨9,13⟩ ⟨0,0⟩ ⟨32,0⟩ 5) (.splitY3 (.leafQ3 7) .skip)) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨63,-111⟩ 2) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨65,-110⟩ 3) (.leafQ3 4)))))
private theorem c_2 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (622592) (622592) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (589824) (622592) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_4 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (557056) (622592) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨37,-52⟩ 2)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 6))))
private theorem c_5 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (622592) (606208) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨67,-109⟩ 3) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))))
private theorem c_6 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (622592) (638976) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (622592) (622592) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (589824) (622592) (65536) (32768) t_8 = true := combine_splitX3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitX2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (589824) (622592) (65536) (32768) t_9 = true := combine_splitX2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨128,12⟩ ⟨-30,-75⟩ ⟨0,0⟩ 4) (.leaf ⟨-35,62⟩ ⟨64,7⟩ ⟨0,0⟩ 3))))
private theorem c_10 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (557056) (622592) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-13,-26⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-12,-25⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨128,0⟩ ⟨-11,-27⟩ ⟨0,0⟩ 3) (.splitY3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_11 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (622592) (606208) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-21,-42⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-33,-68⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨144,-16⟩ ⟨-47,-75⟩ ⟨0,0⟩ 6) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_12 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (622592) (606208) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (606208) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨-13,-25⟩ ⟨0,0⟩ 2) (.leafQ3 4)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_14 : checkTwoVarTree true (-196608) (950272) (65536) (32768) (622592) (638976) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨136,6⟩ ⟨-36,-71⟩ ⟨0,0⟩ 3) (.leaf ⟨144,4⟩ ⟨-55,-104⟩ ⟨0,0⟩ 3)) (.leafQ3 4)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_15 : checkTwoVarTree true (-196608) (1015808) (65536) (32768) (622592) (638976) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (638976) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (622592) (622592) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX3 t_10 t_17
private theorem c_18 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (589824) (622592) (65536) (32768) t_18 = true := combine_splitX3 (by decide) c_10 c_17
private def t_19 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨-36,-77⟩ ⟨0,0⟩ 5) (.leaf ⟨-29,137⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨112,8⟩ ⟨-19,-80⟩ ⟨0,0⟩ 5) (.leaf ⟨128,2⟩ ⟨-31,-124⟩ ⟨0,0⟩ 3))))
private theorem c_19 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (557056) (622592) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-28⟩ ⟨0,0⟩ 3) (.leafQ3 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨-7,-29⟩ ⟨0,0⟩ 2) (.leafQ3 3)))
private theorem c_20 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (622592) (606208) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨96,2⟩ ⟨-16,-47⟩ ⟨0,0⟩ 3) (.leaf ⟨-66,137⟩ ⟨112,12⟩ ⟨0,0⟩ 2)) (.leafQ3 5)) (.splitX3 (.leaf ⟨128,0⟩ ⟨-19,-79⟩ ⟨0,0⟩ 6) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_21 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (622592) (606208) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (606208) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 2)) (.splitX3 (.leafQ3 5) (.leafQ3 2)))
private theorem c_23 : checkTwoVarTree true (-65536) (950272) (65536) (32768) (622592) (638976) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_24 : checkTwoVarTree true (-65536) (1015808) (65536) (32768) (622592) (638976) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (638976) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (622592) (622592) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX3 t_19 t_26
private theorem c_27 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (589824) (622592) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_19 c_26
private def t_28 : TwoVarTree := .splitX2 t_18 t_27
private theorem c_28 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (589824) (622592) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_18 c_27
private def t_29 : TwoVarTree := .splitY2 t_9 t_28
private theorem c_29 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (622592) (65536) (32768) t_29 = true := combine_splitY2 (by decide) c_9 c_28
private def t_30 : TwoVarTree := .splitY3 t_0 t_29
private theorem c_30 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (589824) (589824) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_0 c_29
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-6,-13⟩ ⟨0,0⟩ 5) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2)))))
private theorem c_31 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (688128) (557056) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 1)))) (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_32 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (753664) (557056) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_34 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (688128) (557056) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip))))
private theorem c_35 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (753664) (557056) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (720896) (557056) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨136,2⟩ ⟨-27,-50⟩ ⟨0,0⟩ 3) (.leafQ3 3)) (.splitX3 (.leaf ⟨132,2⟩ ⟨-20,-47⟩ ⟨0,0⟩ 3) (.leafQ3 3))))
private theorem c_38 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (540672) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_39 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (573440) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (557056) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_41 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (753664) (540672) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 1))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_42 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (753664) (573440) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (753664) (557056) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (720896) (557056) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨72,4⟩ ⟨-8,-27⟩ ⟨0,0⟩ 3) (.leafQ3 3)) (.splitX3 (.leaf ⟨140,0⟩ ⟨-12,-55⟩ ⟨0,0⟩ 3) (.leafQ3 4))))
private theorem c_45 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (540672) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨32,0⟩ ⟨-4,-11⟩ ⟨0,0⟩ 4) (.leafQ3 2))))
private theorem c_46 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (573440) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (557056) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_48 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (540672) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (573440) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (557056) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitX3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (720896) (557056) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX2 t_44 t_51
private theorem c_52 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (720896) (557056) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_44 c_51
private def t_53 : TwoVarTree := .splitY2 t_37 t_52
private theorem c_53 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (557056) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_37 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_54 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (688128) (606208) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_55 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (688128) (638976) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (688128) (622592) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.splitX2 (.leafQ3 2) .skip)))
private theorem c_57 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (753664) (622592) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitX3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-196608) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_58 = true := combine_splitX3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) (.splitX3 (.leafQ3 2) .skip)))) .skip)
private theorem c_59 : checkTwoVarTree true (-65536) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-131072) (851968) (131072) (65536) (720896) (622592) (65536) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_61 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (606208) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 1))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_62 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (638976) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (688128) (622592) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_64 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (753664) (622592) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-196608) (983040) (65536) (65536) (720896) (622592) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_66 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (606208) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_67 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (638976) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (688128) (622592) (32768) (32768) t_68 = true := combine_splitY3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 1))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 1)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_69 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (606208) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 1))))
private theorem c_70 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (638976) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (753664) (622592) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX3 t_68 t_71
private theorem c_72 : checkTwoVarTree true (-65536) (983040) (65536) (65536) (720896) (622592) (65536) (32768) t_72 = true := combine_splitX3 (by decide) c_68 c_71
private def t_73 : TwoVarTree := .splitX2 t_65 t_72
private theorem c_73 : checkTwoVarTree true (-131072) (983040) (131072) (65536) (720896) (622592) (65536) (32768) t_73 = true := combine_splitX2 (by decide) c_65 c_72
private def t_74 : TwoVarTree := .splitY2 t_60 t_73
private theorem c_74 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (622592) (65536) (32768) t_74 = true := combine_splitY2 (by decide) c_60 c_73
private def t_75 : TwoVarTree := .splitY3 t_53 t_74
private theorem c_75 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (720896) (589824) (65536) (65536) t_75 = true := combine_splitY3 (by decide) c_53 c_74
private def t_76 : TwoVarTree := .splitX3 t_30 t_75
private theorem c_76 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (655360) (589824) (131072) (65536) t_76 = true := combine_splitX3 (by decide) c_30 c_75

def s3_tree_150 : TwoVarTree := t_76
theorem s3_cert_150 : checkTwoVarTree true (-131072) (917504) (131072) (131072) (655360) (589824) (131072) (65536) s3_tree_150 = true := c_76

end DualSmale
