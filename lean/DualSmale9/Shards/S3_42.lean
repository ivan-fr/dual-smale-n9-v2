import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨29,-33⟩ 1) (.leaf ⟨35,42⟩ ⟨0,0⟩ ⟨64,4⟩ 2)) (.splitX3 (.leaf ⟨102,103⟩ ⟨0,0⟩ ⟨128,8⟩ 2) (.leaf ⟨112,-2⟩ ⟨0,0⟩ ⟨94,-91⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨126,-10⟩ ⟨0,0⟩ ⟨85,-96⟩ 2) (.leaf ⟨65,69⟩ ⟨0,0⟩ ⟨128,6⟩ 2)) (.splitX3 (.leaf ⟨128,-10⟩ ⟨0,0⟩ ⟨86,-97⟩ 2) (.leaf ⟨112,-6⟩ ⟨0,0⟩ ⟨106,-107⟩ 2))))
private theorem c_0 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (819200) (540672) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨71,100⟩ ⟨0,0⟩ ⟨128,8⟩ 2) (.leaf ⟨57,77⟩ ⟨0,0⟩ ⟨128,12⟩ 2)) (.splitX3 (.leaf ⟨75,99⟩ ⟨0,0⟩ ⟨128,4⟩ 2) .skip)) (.splitX2 (.splitX3 (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨90,-99⟩ 2) (.leaf ⟨57,62⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨108,0⟩ ⟨0,0⟩ ⟨81,-98⟩ 2) (.leaf ⟨96,-2⟩ ⟨0,0⟩ ⟨94,-109⟩ 3))))
private theorem c_1 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (819200) (573440) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (819200) (557056) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨97,-83⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨36,-53⟩ 3))
private theorem c_3 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (884736) (557056) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (851968) (557056) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (851968) (557056) (65536) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (851968) (557056) (65536) (32768) t_6 = true := combine_splitX2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨87,-94⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨88,-93⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨88,-93⟩ 6))
private theorem c_7 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (819200) (540672) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨54,77⟩ ⟨0,0⟩ ⟨128,10⟩ 3) (.leaf ⟨96,-2⟩ ⟨0,0⟩ ⟨110,-125⟩ 3)) (.splitX3 (.leaf ⟨55,77⟩ ⟨0,0⟩ ⟨128,8⟩ 2) (.leaf ⟨16,17⟩ ⟨0,0⟩ ⟨40,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨36,63⟩ ⟨0,0⟩ ⟨112,20⟩ 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨37,62⟩ ⟨0,0⟩ ⟨112,14⟩ 3) (.leafQ3 2))))
private theorem c_8 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (819200) (573440) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (819200) (557056) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.splitY2 (.leafQ3 5) (.leafQ3 3)))
private theorem c_10 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (884736) (557056) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (851968) (557056) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨90,-91⟩ 5)) .skip) .skip)
private theorem c_12 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (851968) (557056) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (851968) (557056) (65536) (32768) t_13 = true := combine_splitX2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY2 t_6 t_13
private theorem c_14 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (851968) (557056) (65536) (32768) t_14 = true := combine_splitY2 (by decide) c_6 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨103,-103⟩ 3) (.leaf ⟨96,-4⟩ ⟨0,0⟩ ⟨94,-127⟩ 3)) (.splitX3 (.leaf ⟨55,85⟩ ⟨0,0⟩ ⟨128,12⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨56,4⟩ ⟨0,0⟩ ⟨57,-58⟩ 3) (.leaf ⟨39,58⟩ ⟨0,0⟩ ⟨128,12⟩ 3)) (.splitX3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨113,-115⟩ 3) .skip)))
private theorem c_15 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (819200) (606208) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨19,40⟩ ⟨0,0⟩ ⟨64,12⟩ 5) (.leaf ⟨16,28⟩ ⟨0,0⟩ ⟨62,9⟩ 2)) .skip) (.splitX2 (.splitX3 (.leaf ⟨38,69⟩ ⟨0,0⟩ ⟨128,14⟩ 5) (.leaf ⟨80,-18⟩ ⟨0,0⟩ ⟨68,-167⟩ 2)) .skip))
private theorem c_16 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (819200) (638976) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (819200) (622592) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY3 (.leaf ⟨72,-12⟩ ⟨0,0⟩ ⟨115,-157⟩ 6) .skip)
private theorem c_18 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (884736) (622592) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (851968) (622592) (65536) (32768) t_19 = true := combine_splitX3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .skip
private theorem c_20 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (851968) (622592) (65536) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (851968) (622592) (65536) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨24,0⟩ ⟨0,0⟩ ⟨26,-29⟩ 3) (.leaf ⟨48,4⟩ ⟨0,0⟩ ⟨67,-74⟩ 3)) (.splitX3 (.leaf ⟨55,72⟩ ⟨0,0⟩ ⟨146,12⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨42,57⟩ ⟨0,0⟩ ⟨128,10⟩ 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨57,-65⟩ 4) (.leafQ3 2))))
private theorem c_22 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (819200) (606208) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨48,8⟩ ⟨0,0⟩ ⟨59,-66⟩ 5) (.leaf ⟨29,43⟩ ⟨0,0⟩ ⟨132,4⟩ 3)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨29,35⟩ ⟨0,0⟩ ⟨136,-6⟩ 3)) (.splitX3 (.leafQ3 4) .skip)))
private theorem c_23 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (819200) (638976) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitY3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (819200) (622592) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨16,-1⟩ ⟨0,0⟩ ⟨37,-41⟩ 4) (.leaf ⟨21,19⟩ ⟨0,0⟩ ⟨120,0⟩ 5)) .skip)
private theorem c_25 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (884736) (622592) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (851968) (622592) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (851968) (622592) (65536) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (851968) (622592) (65536) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitY2 t_21 t_28
private theorem c_29 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (851968) (622592) (65536) (32768) t_29 = true := combine_splitY2 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitY3 t_14 t_29
private theorem c_30 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (851968) (589824) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_14 c_29
private def t_31 : TwoVarTree := .skip
private theorem c_31 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (983040) (589824) (65536) (65536) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (917504) (589824) (131072) (65536) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (-655360) (131072) (131072) (131072) (917504) (589824) (131072) (65536) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (917504) (589824) (131072) (65536) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨88,-93⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨89,-92⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨62,67⟩ ⟨0,0⟩ ⟨162,0⟩ 2) (.leafQ3 2)) (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨119,-126⟩ 2) (.leafQ3 2))))
private theorem c_35 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (819200) (540672) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨115,-129⟩ 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨24,1⟩ ⟨0,0⟩ ⟨29,-32⟩ 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leaf ⟨48,53⟩ ⟨0,0⟩ ⟨150,-8⟩ 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨109,-128⟩ 3) (.leafQ3 2))))
private theorem c_36 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (819200) (573440) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (819200) (557056) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY3 (.leafQ3 4) (.leafQ3 4))
private theorem c_38 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (884736) (557056) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (851968) (557056) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨90,-91⟩ 3) .skip) (.splitX2 (.splitX3 (.leaf ⟨43,62⟩ ⟨0,0⟩ ⟨136,20⟩ 2) (.leafQ3 2)) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,6⟩ ⟨0,0⟩ ⟨117,-128⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨110,-127⟩ 3) (.leafQ3 2)) .skip))) .skip)
private theorem c_40 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (851968) (557056) (65536) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (851968) (557056) (65536) (32768) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 6)) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 .skip (.leafQ3 3)))) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_42 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (851968) (557056) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_43 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (819200) (557056) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY3 (.leafQ3 2) (.leafQ3 2))
private theorem c_44 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (884736) (557056) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitX3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (851968) (557056) (65536) (32768) t_45 = true := combine_splitX3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := .splitX2 t_42 t_45
private theorem c_46 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (851968) (557056) (65536) (32768) t_46 = true := combine_splitX2 (by decide) c_42 c_45
private def t_47 : TwoVarTree := .splitY2 t_41 t_46
private theorem c_47 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (557056) (65536) (32768) t_47 = true := combine_splitY2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨23,50⟩ ⟨0,0⟩ ⟨108,24⟩ 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨80,-2⟩ ⟨0,0⟩ ⟨99,-129⟩ 4) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_48 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (819200) (606208) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨4,9⟩ ⟨0,0⟩ ⟨34,8⟩ 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨17,36⟩ ⟨0,0⟩ ⟨136,32⟩ 3))) (.splitX2 (.leafQ3 5) (.leafQ3 5)))
private theorem c_49 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (819200) (638976) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY3 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (819200) (622592) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitY3 (.leafQ3 4) .skip)
private theorem c_51 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (884736) (622592) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (851968) (622592) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip)) .skip) .skip)
private theorem c_53 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (851968) (622592) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (851968) (622592) (65536) (32768) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) (.splitX2 .skip (.leafQ3 3))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 2)))) (.splitY3 (.leafQ3 2) .skip))
private theorem c_55 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (851968) (622592) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 2) .skip))) (.splitY3 (.leafQ3 2) .skip))
private theorem c_56 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (851968) (622592) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX2 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (851968) (622592) (65536) (32768) t_57 = true := combine_splitX2 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY2 t_54 t_57
private theorem c_58 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (622592) (65536) (32768) t_58 = true := combine_splitY2 (by decide) c_54 c_57
private def t_59 : TwoVarTree := .splitY3 t_47 t_58
private theorem c_59 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (589824) (65536) (65536) t_59 = true := combine_splitY3 (by decide) c_47 c_58
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (983040) (589824) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (917504) (589824) (131072) (65536) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip)) .skip) .skip) .skip)) .skip) .skip)
private theorem c_62 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (917504) (589824) (131072) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (917504) (589824) (131072) (65536) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY2 t_34 t_63
private theorem c_64 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (589824) (131072) (65536) t_64 = true := combine_splitY2 (by decide) c_34 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,16⟩ ⟨0,0⟩ ⟨124,-135⟩ 3) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨80,10⟩ ⟨0,0⟩ ⟨109,-134⟩ 3) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨28,39⟩ ⟨0,0⟩ ⟨112,-10⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨72,-12⟩ ⟨0,0⟩ ⟨67,-181⟩ 2) .skip) .skip))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨18,-4⟩ ⟨0,0⟩ ⟨18,-43⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨11,19⟩ ⟨0,0⟩ ⟨64,8⟩ 4) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,37⟩ ⟨0,0⟩ ⟨124,28⟩ 2) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨26,25⟩ ⟨1,0⟩ ⟨204,6⟩ 6) .skip) .skip))) .skip) .skip)) .skip) .skip) .skip)
private theorem c_65 : checkTwoVarTree true (-786432) (131072) (262144) (131072) (917504) (720896) (131072) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨17,27⟩ ⟨0,0⟩ ⟨104,4⟩ 4) .skip) (.splitX3 (.leaf ⟨17,27⟩ ⟨0,0⟩ ⟨104,8⟩ 4) .skip)) (.splitX2 (.leafQ3 4) (.leafQ3 4))) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3)))) .skip) .skip)
private theorem c_66 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (851968) (688128) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.leafQ3 4)) (.splitY2 (.leafQ3 5) (.leafQ3 3))) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 4)) (.splitY2 .skip (.leafQ3 3))) .skip))
private theorem c_67 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (851968) (688128) (65536) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (688128) (65536) (32768) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .skip
private theorem c_69 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (753664) (65536) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (851968) (720896) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .skip
private theorem c_71 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (983040) (720896) (65536) (65536) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX3 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (917504) (720896) (131072) (65536) t_72 = true := combine_splitX3 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (-655360) (393216) (131072) (131072) (917504) (720896) (131072) (65536) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-786432) (393216) (262144) (131072) (917504) (720896) (131072) (65536) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitY2 t_65 t_74
private theorem c_75 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (720896) (131072) (65536) t_75 = true := combine_splitY2 (by decide) c_65 c_74
private def t_76 : TwoVarTree := .splitY3 t_64 t_75
private theorem c_76 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (655360) (131072) (131072) t_76 = true := combine_splitY3 (by decide) c_64 c_75

def s3_tree_42 : TwoVarTree := t_76
theorem s3_cert_42 : checkTwoVarTree true (-786432) (262144) (262144) (262144) (917504) (655360) (131072) (131072) s3_tree_42 = true := c_76

end DualSmale
