import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (557056) (622592) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (606208) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨148,-4⟩ ⟨-11,-11⟩ ⟨57,-119⟩ 2) (.splitY3 (.leaf ⟨28,39⟩ ⟨0,0⟩ ⟨136,-14⟩ 4) (.leaf ⟨23,28⟩ ⟨1,-2⟩ ⟨180,-16⟩ 2))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨29,-57⟩ 2) (.leaf ⟨7,14⟩ ⟨0,0⟩ ⟨32,0⟩ 5)))
private theorem c_3 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (622592) (638976) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨56,-115⟩ 2) (.splitY3 (.leaf ⟨17,27⟩ ⟨1,-5⟩ ⟨168,16⟩ 2) (.leaf ⟨19,25⟩ ⟨1,-5⟩ ⟨200,0⟩ 2))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨29,-57⟩ 2) (.splitY3 (.leaf ⟨9,17⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leafQ3 4))))
private theorem c_4 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (622592) (638976) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (638976) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (622592) (622592) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (589824) (622592) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_8 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (557056) (622592) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_9 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (622592) (606208) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨60,-113⟩ 2) (.splitY3 (.leaf ⟨18,33⟩ ⟨1,-1⟩ ⟨184,32⟩ 2) (.leaf ⟨9,13⟩ ⟨0,-1⟩ ⟨80,0⟩ 2))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨31,-56⟩ 2) (.splitY3 (.leaf ⟨60,0⟩ ⟨0,0⟩ ⟨118,-181⟩ 6) (.leafQ3 4))))
private theorem c_10 : checkTwoVarTree true (-327680) (819200) (65536) (32768) (622592) (638976) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨17,26⟩ ⟨0,0⟩ ⟨64,0⟩ 7) (.splitY3 (.leafQ3 5) (.leafQ3 3))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨31,-56⟩ 2) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_11 : checkTwoVarTree true (-327680) (884736) (65536) (32768) (622592) (638976) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (622592) (638976) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (622592) (622592) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitX3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (589824) (622592) (65536) (32768) t_14 = true := combine_splitX3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitX2 t_7 t_14
private theorem c_15 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (589824) (622592) (65536) (32768) t_15 = true := combine_splitX2 (by decide) c_7 c_14
private def t_16 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) .skip)
private theorem c_16 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (557056) (622592) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨-7,-27⟩ ⟨0,0⟩ 2) (.leaf ⟨31,52⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX3 (.leaf ⟨128,0⟩ ⟨-9,-10⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨-4,-5⟩ ⟨0,0⟩ 2))) .skip)
private theorem c_17 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (622592) (606208) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨56,-115⟩ 2) (.splitY3 (.leaf ⟨21,28⟩ ⟨3,-15⟩ ⟨128,0⟩ 3) (.leafQ3 3))) (.splitX3 (.splitY2 (.leaf ⟨72,0⟩ ⟨-22,-21⟩ ⟨33,-61⟩ 4) (.leaf ⟨23,34⟩ ⟨6,-26⟩ ⟨38,0⟩ 3)) (.splitY3 (.leafQ3 3) (.leafQ3 3)))) .skip)
private theorem c_18 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (622592) (638976) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (622592) (622592) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_16 t_19
private theorem c_20 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (589824) (622592) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_16 c_19
private def t_21 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_21 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (557056) (622592) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-8,-11⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-14,-23⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨32,0⟩ ⟨-2,-19⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-14,-21⟩ ⟨0,0⟩ 2)) .skip) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨-27,125⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leafQ3 3)) (.leaf ⟨9,12⟩ ⟨4,-7⟩ ⟨0,0⟩ 3)) .skip)))
private theorem c_22 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (606208) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨60,-113⟩ 3) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leaf ⟨21,32⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 6)) (.leafQ3 4)))
private theorem c_23 : checkTwoVarTree true (-327680) (950272) (65536) (32768) (622592) (638976) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨20,36⟩ ⟨11,-26⟩ ⟨78,8⟩ 5) .skip) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨21,30⟩ ⟨7,-21⟩ ⟨38,0⟩ 2) (.leafQ3 2)) .skip) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_24 : checkTwoVarTree true (-327680) (1015808) (65536) (32768) (622592) (638976) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (638976) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (622592) (622592) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX3 t_21 t_26
private theorem c_27 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (589824) (622592) (65536) (32768) t_27 = true := combine_splitX3 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitX2 t_20 t_27
private theorem c_28 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (589824) (622592) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := .splitY2 t_15 t_28
private theorem c_29 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (622592) (65536) (32768) t_29 = true := combine_splitY2 (by decide) c_15 c_28
private def t_30 : TwoVarTree := .splitY3 t_0 t_29
private theorem c_30 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (589824) (589824) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_0 c_29
private def t_31 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_31 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (540672) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3)) (.splitX3 (.leaf ⟨42,63⟩ ⟨0,-12⟩ ⟨112,8⟩ 3) (.leafQ3 2))))
private theorem c_32 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (573440) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (557056) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5)) (.splitX2 (.leafQ3 4) (.leafQ3 3)))
private theorem c_34 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (753664) (540672) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_35 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (753664) (573440) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (753664) (557056) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX3 t_33 t_36
private theorem c_37 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_38 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (688128) (540672) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3))) (.splitX2 (.splitX3 (.leaf ⟨32,0⟩ ⟨-2,-3⟩ ⟨0,0⟩ 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨-7,-12⟩ ⟨0,0⟩ 3) (.leafQ3 2))))
private theorem c_39 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (688128) (573440) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (688128) (557056) (32768) (32768) t_40 = true := combine_splitY3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_41 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (753664) (557056) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_37 t_42
private theorem c_43 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (720896) (557056) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_37 c_42
private def t_44 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨-3,-13⟩ ⟨0,0⟩ 6) (.leafQ3 2)) (.splitX3 (.leaf ⟨25,28⟩ ⟨0,-8⟩ ⟨102,-8⟩ 4) (.leafQ3 2))) .skip))
private theorem c_44 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (688128) (557056) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) .skip))
private theorem c_45 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (753664) (557056) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (720896) (557056) (65536) (32768) t_46 = true := combine_splitX3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_47 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (540672) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨68,-4⟩ ⟨-11,-11⟩ ⟨56,-88⟩ 7) (.leafQ3 2)) (.splitX3 (.leafQ3 5) (.leafQ3 2))) (.splitX2 (.splitX3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 3)) (.splitX3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 3))))
private theorem c_48 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (573440) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (557056) (32768) (32768) t_49 = true := combine_splitY3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_50 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (753664) (540672) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_51 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (753664) (573440) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (753664) (557056) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitX3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (720896) (557056) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitX2 t_46 t_53
private theorem c_54 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (720896) (557056) (65536) (32768) t_54 = true := combine_splitX2 (by decide) c_46 c_53
private def t_55 : TwoVarTree := .splitY2 t_43 t_54
private theorem c_55 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (557056) (65536) (32768) t_55 = true := combine_splitY2 (by decide) c_43 c_54
private def t_56 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨19,21⟩ ⟨0,-2⟩ ⟨94,-10⟩ 3) (.leafQ3 3)) (.splitX3 (.leaf ⟨12,15⟩ ⟨0,-1⟩ ⟨80,0⟩ 3) (.leafQ3 2)))
private theorem c_56 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (688128) (606208) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨23,22⟩ ⟨0,-4⟩ ⟨142,-22⟩ 6) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 2)))
private theorem c_57 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (688128) (606208) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (606208) (32768) (16384) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 2)) (.splitX3 (.leafQ3 5) (.leafQ3 2)))
private theorem c_59 : checkTwoVarTree true (-458752) (819200) (65536) (32768) (688128) (638976) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_60 : checkTwoVarTree true (-458752) (884736) (65536) (32768) (688128) (638976) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitY2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (638976) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY3 t_58 t_61
private theorem c_62 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (688128) (622592) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_58 c_61
private def t_63 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_63 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (753664) (622592) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-458752) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨74,-105⟩ 2) (.leafQ3 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨75,-104⟩ 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_65 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (688128) (606208) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_66 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (688128) (638976) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (688128) (622592) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 4)))
private theorem c_68 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (753664) (622592) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-327680) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitX2 t_64 t_69
private theorem c_70 : checkTwoVarTree true (-393216) (851968) (131072) (65536) (720896) (622592) (65536) (32768) t_70 = true := combine_splitX2 (by decide) c_64 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip))
private theorem c_71 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (688128) (622592) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip))
private theorem c_72 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (753664) (622592) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-458752) (983040) (65536) (65536) (720896) (622592) (65536) (32768) t_73 = true := combine_splitX3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_74 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (606208) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_75 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (638976) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (688128) (622592) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_77 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (753664) (622592) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-327680) (983040) (65536) (65536) (720896) (622592) (65536) (32768) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (-393216) (983040) (131072) (65536) (720896) (622592) (65536) (32768) t_79 = true := combine_splitX2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitY2 t_70 t_79
private theorem c_80 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (622592) (65536) (32768) t_80 = true := combine_splitY2 (by decide) c_70 c_79
private def t_81 : TwoVarTree := .splitY3 t_55 t_80
private theorem c_81 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (720896) (589824) (65536) (65536) t_81 = true := combine_splitY3 (by decide) c_55 c_80
private def t_82 : TwoVarTree := .splitX3 t_30 t_81
private theorem c_82 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (655360) (589824) (131072) (65536) t_82 = true := combine_splitX3 (by decide) c_30 c_81

def s3_tree_149 : TwoVarTree := t_82
theorem s3_cert_149 : checkTwoVarTree true (-393216) (917504) (131072) (131072) (655360) (589824) (131072) (65536) s3_tree_149 = true := c_82

end DualSmale
