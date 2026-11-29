import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (589824) (589824) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (720896) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_2 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (557056) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨81,-99⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨41,-49⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨81,-99⟩ 3) .skip) (.splitX3 (.leaf ⟨36,0⟩ ⟨0,0⟩ ⟨49,-50⟩ 3) (.leaf ⟨42,33⟩ ⟨0,0⟩ ⟨144,-28⟩ 3))))
private theorem c_3 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (540672) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨47,54⟩ ⟨0,0⟩ ⟨128,-8⟩ 3) (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨133,-147⟩ 4)) (.splitX3 (.leaf ⟨96,4⟩ ⟨0,0⟩ ⟨117,-134⟩ 3) (.leaf ⟨32,49⟩ ⟨0,0⟩ ⟨146,24⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨41,47⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨80,2⟩ ⟨0,0⟩ ⟨107,-134⟩ 4) (.leafQ3 2))))
private theorem c_4 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (573440) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (557056) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (720896) (557056) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX2 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (720896) (557056) (65536) (32768) t_7 = true := combine_splitX2 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .skip
private theorem c_8 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (720896) (622592) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)
private theorem c_9 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (606208) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨44,2⟩ ⟨0,0⟩ ⟨33,-57⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨64,-111⟩ 2)) (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨24,-43⟩ 5) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨33,-55⟩ 2)))
private theorem c_10 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (688128) (638976) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨44,77⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨38,53⟩ ⟨0,0⟩ ⟨146,0⟩ 3) (.leaf ⟨19,30⟩ ⟨1,0⟩ ⟨214,36⟩ 4))) (.splitX3 (.leaf ⟨23,39⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY3 (.leaf ⟨23,51⟩ ⟨0,0⟩ ⟨126,20⟩ 3) (.leaf ⟨12,53⟩ ⟨0,0⟩ ⟨128,40⟩ 3))))
private theorem c_11 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (688128) (638976) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (638976) (32768) (16384) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY3 t_9 t_12
private theorem c_13 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (622592) (32768) (32768) t_13 = true := combine_splitY3 (by decide) c_9 c_12
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨101,-137⟩ 5) (.leafQ3 2)) (.splitX3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨61,-84⟩ 5) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_14 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (606208) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 5) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_15 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (638976) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (622592) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX3 t_13 t_16
private theorem c_17 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (720896) (622592) (65536) (32768) t_17 = true := combine_splitX3 (by decide) c_13 c_16
private def t_18 : TwoVarTree := .splitX2 t_8 t_17
private theorem c_18 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (720896) (622592) (65536) (32768) t_18 = true := combine_splitX2 (by decide) c_8 c_17
private def t_19 : TwoVarTree := .splitY3 t_7 t_18
private theorem c_19 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (720896) (589824) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_7 c_18
private def t_20 : TwoVarTree := .splitX3 t_0 t_19
private theorem c_20 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (655360) (589824) (131072) (65536) t_20 = true := combine_splitX3 (by decide) c_0 c_19
private def t_21 : TwoVarTree := .skip
private theorem c_21 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (655360) (589824) (131072) (65536) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) .skip)
private theorem c_22 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (589824) (589824) (65536) (65536) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX2 .skip (.splitX3 (.leaf ⟨51,69⟩ ⟨0,0⟩ ⟨188,16⟩ 3) (.leafQ3 2))) (.splitX2 .skip (.splitX3 (.leaf ⟨21,48⟩ ⟨0,0⟩ ⟨128,28⟩ 5) (.leafQ3 2))))) .skip)
private theorem c_23 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (720896) (557056) (65536) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨54,79⟩ ⟨0,0⟩ ⟨160,-2⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨69,-108⟩ 2)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨60,-113⟩ 2) (.leaf ⟨37,52⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip)))
private theorem c_24 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (720896) (622592) (65536) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (720896) (589824) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitX3 t_22 t_25
private theorem c_26 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (655360) (589824) (131072) (65536) t_26 = true := combine_splitX3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX2 t_21 t_26
private theorem c_27 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (655360) (589824) (131072) (65536) t_27 = true := combine_splitX2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := .splitY2 t_20 t_27
private theorem c_28 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (655360) (589824) (131072) (65536) t_28 = true := combine_splitY2 (by decide) c_20 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)))
private theorem c_29 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (589824) (589824) (65536) (65536) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))))
private theorem c_30 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (589824) (589824) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (589824) (589824) (65536) (65536) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_32 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (688128) (557056) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨83,-97⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨21,-24⟩ 3)) (.splitX2 (.splitX3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨113,-115⟩ 3) (.leaf ⟨43,33⟩ ⟨0,0⟩ ⟨152,-28⟩ 3)) (.splitX3 (.leaf ⟨19,16⟩ ⟨0,0⟩ ⟨48,-4⟩ 3) (.leafQ3 2))))
private theorem c_33 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (753664) (540672) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨48,4⟩ ⟨0,0⟩ ⟨61,-67⟩ 3) (.leafQ3 2)) (.splitX3 (.leaf ⟨43,60⟩ ⟨0,0⟩ ⟨144,10⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨118,-133⟩ 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨80,8⟩ ⟨0,0⟩ ⟨127,-133⟩ 4) (.leafQ3 2))))
private theorem c_34 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (753664) (573440) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (753664) (557056) (32768) (32768) t_35 = true := combine_splitY3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitX3 t_32 t_35
private theorem c_36 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (720896) (557056) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨31,32⟩ ⟨0,0⟩ ⟨76,0⟩ 2) (.leafQ3 2)) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨28,47⟩ ⟨0,0⟩ ⟨128,20⟩ 4) .skip) .skip))))
private theorem c_37 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (720896) (557056) (65536) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (720896) (557056) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_39 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (557056) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨60,0⟩ ⟨0,0⟩ ⟨97,-107⟩ 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨37,41⟩ ⟨0,0⟩ ⟨140,0⟩ 4) (.leafQ3 2))) (.splitX2 (.splitX3 (.leaf ⟨72,0⟩ ⟨0,0⟩ ⟨129,-155⟩ 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨22,0⟩ ⟨0,0⟩ ⟨41,-51⟩ 5) (.leafQ3 2))))
private theorem c_40 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (753664) (540672) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨138,-157⟩ 5) (.leafQ3 2)) (.splitX3 (.leaf ⟨27,48⟩ ⟨0,0⟩ ⟨148,24⟩ 5) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_41 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (753664) (573440) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (753664) (557056) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX3 t_39 t_42
private theorem c_43 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (720896) (557056) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_39 c_42
private def t_44 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_44 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (688128) (557056) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨50,0⟩ ⟨0,0⟩ ⟨91,-97⟩ 4) (.leafQ3 2)) (.splitX3 (.leaf ⟨12,0⟩ ⟨0,0⟩ ⟨23,-24⟩ 4) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_45 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (753664) (540672) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_46 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (753664) (573440) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (753664) (557056) (32768) (32768) t_47 = true := combine_splitY3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX3 t_44 t_47
private theorem c_48 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (720896) (557056) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_44 c_47
private def t_49 : TwoVarTree := .splitX2 t_43 t_48
private theorem c_49 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (720896) (557056) (65536) (32768) t_49 = true := combine_splitX2 (by decide) c_43 c_48
private def t_50 : TwoVarTree := .splitY2 t_38 t_49
private theorem c_50 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (720896) (557056) (65536) (32768) t_50 = true := combine_splitY2 (by decide) c_38 c_49
private def t_51 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨90,0⟩ ⟨0,0⟩ ⟨81,-110⟩ 4) (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨108,-163⟩ 7)) (.splitX3 (.leaf ⟨51,70⟩ ⟨0,0⟩ ⟨136,0⟩ 4) (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨95,-138⟩ 8))))
private theorem c_51 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (688128) (606208) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨96,4⟩ ⟨0,0⟩ ⟨81,-128⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨67,-109⟩ 2)) (.splitX3 (.leaf ⟨96,8⟩ ⟨0,0⟩ ⟨87,-128⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨69,-108⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨47,78⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨19,26⟩ ⟨0,0⟩ ⟨64,0⟩ 6)) (.splitX3 (.leaf ⟨49,78⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨39,52⟩ ⟨0,0⟩ ⟨128,0⟩ 5))))
private theorem c_52 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (688128) (638976) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitY3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (688128) (622592) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨112,-135⟩ 5) (.leafQ3 2)) (.splitX3 (.leaf ⟨19,26⟩ ⟨0,0⟩ ⟨72,0⟩ 5) .skip)) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_54 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (753664) (606208) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 2)) .skip) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) .skip)))
private theorem c_55 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (753664) (638976) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (753664) (622592) (32768) (32768) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_53 t_56
private theorem c_57 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (720896) (622592) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨53,73⟩ ⟨0,0⟩ ⟨146,0⟩ 4) (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨105,-137⟩ 8)) (.splitX3 (.leaf ⟨94,0⟩ ⟨0,0⟩ ⟨93,-128⟩ 4) .skip))) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨33,57⟩ ⟨1,-1⟩ ⟨168,18⟩ 3) .skip) .skip))) .skip)
private theorem c_58 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (720896) (622592) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (720896) (622592) (65536) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨39,80⟩ ⟨0,0⟩ ⟨154,20⟩ 5) (.leaf ⟨15,27⟩ ⟨0,0⟩ ⟨64,0⟩ 5)) (.splitX3 (.leaf ⟨10,14⟩ ⟨0,0⟩ ⟨31,-1⟩ 5) (.leaf ⟨31,54⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨54,73⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨29,55⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨33,-55⟩ 2) (.leaf ⟨31,55⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_60 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (606208) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨61,-112⟩ 2) (.splitY3 (.leaf ⟨23,36⟩ ⟨0,0⟩ ⟨116,0⟩ 3) (.leaf ⟨22,27⟩ ⟨1,-1⟩ ⟨216,2⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨63,-111⟩ 2) (.splitY3 (.leaf ⟨20,36⟩ ⟨1,-1⟩ ⟨192,40⟩ 3) (.leaf ⟨20,32⟩ ⟨1,-1⟩ ⟨216,36⟩ 3))))
private theorem c_61 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (688128) (638976) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,13⟩ ⟨0,0⟩ ⟨37,-2⟩ 3) (.leaf ⟨29,39⟩ ⟨0,0⟩ ⟨134,-20⟩ 4)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨20,28⟩ ⟨1,-2⟩ ⟨178,8⟩ 6) (.leaf ⟨20,25⟩ ⟨1,-2⟩ ⟨204,4⟩ 4)) (.leafQ3 3)))
private theorem c_62 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (688128) (638976) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (638976) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (688128) (622592) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_65 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (753664) (606208) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 4) (.leafQ3 4)))
private theorem c_66 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (753664) (638976) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (753664) (622592) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX3 t_64 t_67
private theorem c_68 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (720896) (622592) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨41,57⟩ ⟨0,0⟩ ⟨132,-6⟩ 5) (.leaf ⟨16,27⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitX3 (.leaf ⟨35,57⟩ ⟨0,0⟩ ⟨132,8⟩ 6) (.leaf ⟨33,54⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨67,-109⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨73,-105⟩ 2)) (.splitX3 (.leaf ⟨38,49⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leafQ3 5))))
private theorem c_69 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (688128) (606208) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨65,-110⟩ 2) (.leafQ3 8)) (.splitX3 (.leaf ⟨34,53⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leafQ3 5))) (.splitX2 (.splitX3 (.leaf ⟨19,28⟩ ⟨1,-1⟩ ⟨184,16⟩ 5) (.leafQ3 3)) (.splitX3 (.leaf ⟨33,54⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3))))
private theorem c_70 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (688128) (638976) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (688128) (622592) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) .skip)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5)))
private theorem c_72 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (753664) (606208) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) .skip) .skip) (.splitX2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_73 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (753664) (638976) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (753664) (622592) (32768) (32768) t_74 = true := combine_splitY3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX3 t_71 t_74
private theorem c_75 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (720896) (622592) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_71 c_74
private def t_76 : TwoVarTree := .splitX2 t_68 t_75
private theorem c_76 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (720896) (622592) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_68 c_75
private def t_77 : TwoVarTree := .splitY2 t_59 t_76
private theorem c_77 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (720896) (622592) (65536) (32768) t_77 = true := combine_splitY2 (by decide) c_59 c_76
private def t_78 : TwoVarTree := .splitY3 t_50 t_77
private theorem c_78 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (720896) (589824) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_50 c_77
private def t_79 : TwoVarTree := .splitX3 t_31 t_78
private theorem c_79 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (655360) (589824) (131072) (65536) t_79 = true := combine_splitX3 (by decide) c_31 c_78
private def t_80 : TwoVarTree := .splitX2 t_28 t_79
private theorem c_80 : checkTwoVarTree true (-786432) (655360) (262144) (131072) (655360) (589824) (131072) (65536) t_80 = true := combine_splitX2 (by decide) c_28 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (655360) (589824) (131072) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) .skip)) .skip)
private theorem c_82 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (589824) (589824) (65536) (65536) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_83 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (589824) (557056) (65536) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_84 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (622592) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_85 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (606208) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨47,92⟩ ⟨0,0⟩ ⟨136,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨59,-114⟩ 2)) (.splitX3 (.leaf ⟨88,0⟩ ⟨0,0⟩ ⟨63,-124⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨61,-113⟩ 2))) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨53,-117⟩ 2) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨59,-114⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨55,-116⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨61,-113⟩ 3))))
private theorem c_86 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (638976) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (622592) (32768) (32768) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX3 t_84 t_87
private theorem c_88 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (589824) (622592) (65536) (32768) t_88 = true := combine_splitX3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitY3 t_83 t_88
private theorem c_89 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (589824) (589824) (65536) (65536) t_89 = true := combine_splitY3 (by decide) c_83 c_88
private def t_90 : TwoVarTree := .splitX2 t_82 t_89
private theorem c_90 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (589824) (589824) (65536) (65536) t_90 = true := combine_splitX2 (by decide) c_82 c_89
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (589824) (589824) (65536) (65536) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (589824) (589824) (65536) (65536) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 2))) .skip)))
private theorem c_93 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_94 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (540672) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨37,49⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 6))) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) .skip) (.leafQ3 4)) (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 3))))
private theorem c_95 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (573440) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (557056) (32768) (32768) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5)))
private theorem c_97 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (753664) (540672) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 5)) (.splitX2 (.leafQ3 4) (.leafQ3 3)))
private theorem c_98 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (753664) (573440) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY3 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (753664) (557056) (32768) (32768) t_99 = true := combine_splitY3 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX3 t_96 t_99
private theorem c_100 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_100 = true := combine_splitX3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .splitX2 t_93 t_100
private theorem c_101 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (720896) (557056) (65536) (32768) t_101 = true := combine_splitX2 (by decide) c_93 c_100
private def t_102 : TwoVarTree := .skip
private theorem c_102 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (720896) (557056) (65536) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY2 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (720896) (557056) (65536) (32768) t_103 = true := combine_splitY2 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨36,49⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leafQ3 4))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨20,20⟩ ⟨1,-1⟩ ⟨212,-20⟩ 3) (.leafQ3 3)) (.leafQ3 3))) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip)))
private theorem c_104 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨37,49⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leafQ3 3)) (.splitX3 (.leaf ⟨38,49⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leafQ3 3))) (.splitX2 (.splitX3 (.leaf ⟨18,25⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leafQ3 3)) (.splitX3 (.leaf ⟨11,15⟩ ⟨1,-2⟩ ⟨88,4⟩ 4) (.leafQ3 2))))
private theorem c_105 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (606208) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨20,24⟩ ⟨1,-1⟩ ⟨200,-8⟩ 2) (.leaf ⟨11,20⟩ ⟨1,-2⟩ ⟨168,32⟩ 3)) (.leafQ3 2)) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 2)))
private theorem c_106 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (688128) (638976) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 2)) (.splitX3 (.leafQ3 4) (.leafQ3 2)))
private theorem c_107 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (688128) (638976) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY2 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (638976) (32768) (16384) t_108 = true := combine_splitY2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitY3 t_105 t_108
private theorem c_109 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (622592) (32768) (32768) t_109 = true := combine_splitY3 (by decide) c_105 c_108
private def t_110 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_110 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (753664) (622592) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_111 = true := combine_splitX3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitX2 t_104 t_111
private theorem c_112 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (720896) (622592) (65536) (32768) t_112 = true := combine_splitX2 (by decide) c_104 c_111
private def t_113 : TwoVarTree := .skip
private theorem c_113 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (720896) (622592) (65536) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY2 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (720896) (622592) (65536) (32768) t_114 = true := combine_splitY2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY3 t_103 t_114
private theorem c_115 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (720896) (589824) (65536) (65536) t_115 = true := combine_splitY3 (by decide) c_103 c_114
private def t_116 : TwoVarTree := .splitX3 t_92 t_115
private theorem c_116 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (655360) (589824) (131072) (65536) t_116 = true := combine_splitX3 (by decide) c_92 c_115
private def t_117 : TwoVarTree := .splitX2 t_81 t_116
private theorem c_117 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (655360) (589824) (131072) (65536) t_117 = true := combine_splitX2 (by decide) c_81 c_116
private def t_118 : TwoVarTree := .splitY2 t_80 t_117
private theorem c_118 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (655360) (589824) (131072) (65536) t_118 = true := combine_splitY2 (by decide) c_80 c_117

def s3_tree_141 : TwoVarTree := t_118
theorem s3_cert_141 : checkTwoVarTree true (-786432) (786432) (262144) (262144) (655360) (589824) (131072) (65536) s3_tree_141 = true := c_118

end DualSmale
