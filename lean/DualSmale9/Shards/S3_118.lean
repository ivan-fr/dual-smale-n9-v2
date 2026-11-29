import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (131072) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_1 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (65536) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_2 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (32768) (884736) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)
private theorem c_3 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (98304) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨64,-3⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨41,140⟩ 3) (.leaf ⟨0,0⟩ ⟨92,0⟩ ⟨32,139⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨110,4⟩ ⟨27,157⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-16⟩ ⟨53,161⟩ 3))))) .skip)
private theorem c_4 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (98304) (884736) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_5 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (98304) (868352) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-13⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-14⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨4,-63⟩ ⟨128,0⟩ 5) (.splitX3 (.leaf ⟨4,9⟩ ⟨1,-1⟩ ⟨152,-32⟩ 5) (.leaf ⟨0,0⟩ ⟨-3,-39⟩ ⟨128,-32⟩ 4))) (.splitX2 (.leaf ⟨0,0⟩ ⟨7,-61⟩ ⟨122,-8⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨12,-47⟩ ⟨122,12⟩ 3) (.leaf ⟨0,0⟩ ⟨7,-48⟩ ⟨128,4⟩ 3))))))
private theorem c_6 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (98304) (901120) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (98304) (884736) (32768) (32768) t_7 = true := combine_splitY3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitX2 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (98304) (884736) (32768) (32768) t_8 = true := combine_splitX2 (by decide) c_4 c_7
private def t_9 : TwoVarTree := .splitY2 t_3 t_8
private theorem c_9 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (98304) (884736) (32768) (32768) t_9 = true := combine_splitY2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitX3 t_2 t_9
private theorem c_10 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (65536) (884736) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_2 c_9
private def t_11 : TwoVarTree := .splitY3 t_1 t_10
private theorem c_11 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (65536) (851968) (65536) (65536) t_11 = true := combine_splitY3 (by decide) c_1 c_10
private def t_12 : TwoVarTree := (.leaf ⟨64,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_12 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (196608) (819200) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_13 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (163840) (868352) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨-2,0⟩ ⟨94,-18⟩ ⟨20,147⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨-15,175⟩ 3)) (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-2,-7⟩ 1) (.splitX3 (.leaf ⟨0,0⟩ ⟨-11,-49⟩ ⟨124,-32⟩ 3) (.leaf ⟨1,4⟩ ⟨-1,-4⟩ ⟨154,-22⟩ 4)))) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,128⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨10,-77⟩ ⟨144,6⟩ 4) (.leaf ⟨0,0⟩ ⟨8,-63⟩ ⟨138,6⟩ 5))))
private theorem c_14 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (147456) (901120) (16384) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-28⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,-16⟩ ⟨34,1⟩ 6) (.leaf ⟨0,0⟩ ⟨4,-33⟩ ⟨64,0⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-28⟩ 2) (.leaf ⟨3,6⟩ ⟨0,-2⟩ ⟨200,-72⟩ 5)))
private theorem c_15 : checkTwoVarTree true (-884736) (540672) (32768) (16384) (180224) (901120) (16384) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-28⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨-1,30⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,-49⟩ ⟨118,0⟩ 3) (.leaf ⟨0,0⟩ ⟨-2,-33⟩ ⟨86,-6⟩ 3))))
private theorem c_16 : checkTwoVarTree true (-884736) (573440) (32768) (16384) (180224) (901120) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (180224) (901120) (16384) (16384) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX3 t_14 t_17
private theorem c_18 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (163840) (901120) (32768) (16384) t_18 = true := combine_splitX3 (by decide) c_14 c_17
private def t_19 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,1⟩ ⟨3,-7⟩ ⟨200,72⟩ 8) (.splitX2 (.splitX3 (.leaf ⟨1,2⟩ ⟨1,-9⟩ ⟨194,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-8⟩ ⟨24,4⟩ 3)) (.leaf ⟨1,1⟩ ⟨4,-7⟩ ⟨200,76⟩ 4))))
private theorem c_19 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (147456) (901120) (16384) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-28⟩ 2) (.splitY2 (.leaf ⟨1,3⟩ ⟨-1,-3⟩ ⟨210,-18⟩ 6) (.splitX2 (.leafQ3 4) (.leaf ⟨1,1⟩ ⟨1,-4⟩ ⟨196,4⟩ 4))))
private theorem c_20 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (180224) (901120) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX3 t_19 t_20
private theorem c_21 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (163840) (901120) (32768) (16384) t_21 = true := combine_splitX3 (by decide) c_19 c_20
private def t_22 : TwoVarTree := .splitX2 t_18 t_21
private theorem c_22 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (163840) (901120) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_18 c_21
private def t_23 : TwoVarTree := .splitY3 t_13 t_22
private theorem c_23 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (163840) (884736) (32768) (32768) t_23 = true := combine_splitY3 (by decide) c_13 c_22
private def t_24 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_24 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (163840) (868352) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨-2,0⟩ ⟨96,0⟩ ⟨25,146⟩ 4) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨5,58⟩ 3))) .skip) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨15,-78⟩ ⟨138,8⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-63⟩ ⟨130,0⟩ 4))) .skip))
private theorem c_25 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (163840) (901120) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨174,0⟩ 7) (.splitX3 (.leaf ⟨0,0⟩ ⟨-6,-39⟩ ⟨128,-36⟩ 4) (.leafQ3 3))) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨24,167⟩ 4) (.leaf ⟨1,2⟩ ⟨3,-3⟩ ⟨154,22⟩ 3))))
private theorem c_26 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (147456) (901120) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-14⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨1,1⟩ ⟨2,-7⟩ ⟨170,8⟩ 4) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨5,-63⟩ ⟨148,0⟩ 6) (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-2⟩ ⟨184,-28⟩ 3) (.leaf ⟨1,5⟩ ⟨0,-1⟩ ⟨110,-26⟩ 5)))))
private theorem c_27 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (180224) (901120) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (163840) (901120) (32768) (16384) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX2 t_25 t_28
private theorem c_29 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (163840) (901120) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY3 t_24 t_29
private theorem c_30 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (163840) (884736) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_24 c_29
private def t_31 : TwoVarTree := .splitY2 t_23 t_30
private theorem c_31 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (163840) (884736) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-5,-30⟩ 1) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-52⟩ 2)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_32 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (229376) (868352) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,128⟩ 4)) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,128⟩ 2) (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨1,64⟩ 3)))) .skip)
private theorem c_33 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (229376) (868352) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX2 (.leafQ3 5) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨-7,172⟩ 4) (.leaf ⟨1,2⟩ ⟨0,-3⟩ ⟨200,6⟩ 5)))))
private theorem c_34 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (229376) (868352) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (229376) (868352) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := .splitY2 t_32 t_35
private theorem c_36 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (229376) (868352) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_32 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,-121⟩ 2) (.splitX2 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨5,-96⟩ ⟨128,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,-16⟩ ⟨32,0⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨5,-65⟩ ⟨152,10⟩ 5) (.leafQ3 4))))
private theorem c_37 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (212992) (901120) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.splitX3 (.splitY2 (.leafQ3 3) .skip) (.leaf ⟨0,0⟩ ⟨25,-60⟩ ⟨128,0⟩ 3)) (.leaf ⟨1,2⟩ ⟨-1,-4⟩ ⟨154,-32⟩ 4))) (.splitY2 (.leafQ3 3) (.leaf ⟨1,1⟩ ⟨-1,-4⟩ ⟨128,-48⟩ 6)))
private theorem c_38 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (245760) (901120) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (229376) (901120) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.leafQ3 5)) (.splitY3 (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨154,36⟩ 3) (.leafQ3 3)))
private theorem c_40 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (229376) (901120) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (229376) (901120) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨9,156⟩ 4) (.leaf ⟨0,0⟩ ⟨80,16⟩ ⟨-45,177⟩ 4))) .skip) (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨40,-8⟩ ⟨14,89⟩ 4)) (.splitX2 .skip (.leaf ⟨1,1⟩ ⟨0,-8⟩ ⟨164,-8⟩ 4))) .skip))
private theorem c_42 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (229376) (901120) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,1⟩ ⟨-1,-39⟩ ⟨156,20⟩ 3) (.leaf ⟨1,2⟩ ⟨2,-2⟩ ⟨218,84⟩ 2)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨-5,-63⟩ ⟨140,-16⟩ 4) (.splitX3 (.leaf ⟨-1,6⟩ ⟨2,-4⟩ ⟨200,28⟩ 3) (.leaf ⟨0,0⟩ ⟨7,-40⟩ ⟨120,20⟩ 3))))
private theorem c_43 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (212992) (892928) (16384) (8192) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨0,1⟩ ⟨4,-7⟩ ⟨128,68⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨4,11⟩ ⟨0,-1⟩ ⟨144,-48⟩ 3) (.leaf ⟨4,11⟩ ⟨0,-1⟩ ⟨140,-56⟩ 3)) (.leafQ3 4)))
private theorem c_44 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (212992) (909312) (16384) (8192) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (212992) (901120) (16384) (16384) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨3,-49⟩ ⟨124,8⟩ 6) (.leafQ3 3))) (.splitY2 (.leaf ⟨0,1⟩ ⟨1,-3⟩ ⟨104,52⟩ 8) (.splitX2 (.leaf ⟨0,1⟩ ⟨3,-20⟩ ⟨132,36⟩ 6) (.leaf ⟨0,1⟩ ⟨2,-5⟩ ⟨110,42⟩ 4))))
private theorem c_46 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (245760) (901120) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX3 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (229376) (901120) (32768) (16384) t_47 = true := combine_splitX3 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_42 t_47
private theorem c_48 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (229376) (901120) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_42 c_47
private def t_49 : TwoVarTree := .splitY2 t_41 t_48
private theorem c_49 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (229376) (901120) (32768) (16384) t_49 = true := combine_splitY2 (by decide) c_41 c_48
private def t_50 : TwoVarTree := .splitY3 t_36 t_49
private theorem c_50 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (229376) (884736) (32768) (32768) t_50 = true := combine_splitY3 (by decide) c_36 c_49
private def t_51 : TwoVarTree := .splitX3 t_31 t_50
private theorem c_51 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (196608) (884736) (65536) (32768) t_51 = true := combine_splitX3 (by decide) c_31 c_50
private def t_52 : TwoVarTree := .splitY3 t_12 t_51
private theorem c_52 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (196608) (851968) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_12 c_51
private def t_53 : TwoVarTree := .splitX3 t_11 t_52
private theorem c_53 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (131072) (851968) (131072) (65536) t_53 = true := combine_splitX3 (by decide) c_11 c_52
private def t_54 : TwoVarTree := .splitX2 t_0 t_53
private theorem c_54 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (131072) (851968) (131072) (65536) t_54 = true := combine_splitX2 (by decide) c_0 c_53
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (131072) (851968) (131072) (65536) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .skip
private theorem c_56 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (65536) (851968) (65536) (65536) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_57 : checkTwoVarTree true (-819200) (671744) (32768) (16384) (65536) (819200) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨36,-81⟩ ⟨128,0⟩ 7)) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨37,-87⟩ ⟨152,0⟩ 3) (.leaf ⟨0,0⟩ ⟨80,16⟩ ⟨15,159⟩ 3)))))
private theorem c_58 : checkTwoVarTree true (-819200) (671744) (32768) (16384) (32768) (884736) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨55,151⟩ 3) (.leaf ⟨0,0⟩ ⟨21,-66⟩ ⟨136,10⟩ 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨96,18⟩ ⟨14,175⟩ 3) (.leaf ⟨0,0⟩ ⟨4,-30⟩ ⟨65,-2⟩ 4)))))
private theorem c_59 : checkTwoVarTree true (-819200) (671744) (32768) (16384) (98304) (884736) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-819200) (671744) (32768) (16384) (65536) (884736) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY3 t_57 t_60
private theorem c_61 : checkTwoVarTree true (-819200) (671744) (32768) (16384) (65536) (851968) (65536) (65536) t_61 = true := combine_splitY3 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨56,-131⟩ ⟨204,0⟩ 4) (.leaf ⟨0,0⟩ ⟨44,4⟩ ⟨15,61⟩ 4))) .skip)) (.splitX2 .skip (.splitY3 (.leaf ⟨-1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨88,-2⟩ ⟨38,123⟩ 8) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨7,31⟩ 3) (.leaf ⟨0,0⟩ ⟨10,-73⟩ ⟨130,-8⟩ 3)))))))
private theorem c_62 : checkTwoVarTree true (-819200) (704512) (32768) (16384) (65536) (851968) (65536) (65536) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (65536) (851968) (65536) (65536) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_56 t_63
private theorem c_64 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (65536) (851968) (65536) (65536) t_64 = true := combine_splitX2 (by decide) c_56 c_63
private def t_65 : TwoVarTree := .skip
private theorem c_65 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (196608) (851968) (65536) (65536) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_66 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (196608) (819200) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨34,123⟩ 6)) (.splitX2 .skip (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-15⟩ 1))) (.splitX2 .skip (.splitY2 (.leaf ⟨-1,0⟩ ⟨64,0⟩ ⟨0,0⟩ 3) .skip)))
private theorem c_67 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (163840) (868352) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨10,-75⟩ ⟨146,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨3,-61⟩ ⟨136,-4⟩ 5))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨14,-99⟩ ⟨160,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨37,182⟩ 3))))
private theorem c_68 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (147456) (901120) (16384) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨7,-62⟩ ⟨134,0⟩ 4) (.splitX3 (.leaf ⟨1,2⟩ ⟨0,-2⟩ ⟨184,-16⟩ 3) (.leaf ⟨1,5⟩ ⟨0,-1⟩ ⟨110,-24⟩ 7)))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨8,-45⟩ ⟨80,2⟩ 3) (.leaf ⟨0,0⟩ ⟨12,-61⟩ ⟨128,12⟩ 4))))
private theorem c_69 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (180224) (901120) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (163840) (901120) (32768) (16384) t_70 = true := combine_splitX3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY3 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (163840) (884736) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_67 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨19,-76⟩ ⟨136,12⟩ 3) (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨13,97⟩ 4))) (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨23,-89⟩ ⟨128,0⟩ 5) .skip))) (.splitY2 (.splitX2 .skip (.splitY3 (.leaf ⟨-2,0⟩ ⟨62,0⟩ ⟨19,177⟩ 5) (.leaf ⟨0,0⟩ ⟨80,-16⟩ ⟨45,183⟩ 5))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,15⟩ 4) (.leaf ⟨0,0⟩ ⟨12,-77⟩ ⟨144,12⟩ 3)))))
private theorem c_72 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (229376) (868352) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨0,-63⟩ ⟨152,-10⟩ 7)) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨11,96⟩ 4))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,5⟩ ⟨0,-1⟩ ⟨116,-24⟩ 3) (.leaf ⟨4,11⟩ ⟨0,-1⟩ ⟨148,-62⟩ 3))) (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨3,-63⟩ ⟨148,0⟩ 5))))
private theorem c_73 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (212992) (901120) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨218,46⟩ 4)) (.splitX2 .skip (.leafQ3 4))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨-1,104⟩ 4) (.leaf ⟨2,5⟩ ⟨0,-1⟩ ⟨112,-48⟩ 4))))
private theorem c_74 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (245760) (901120) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (229376) (901120) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY3 t_72 t_75
private theorem c_76 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (229376) (884736) (32768) (32768) t_76 = true := combine_splitY3 (by decide) c_72 c_75
private def t_77 : TwoVarTree := .splitX3 t_71 t_76
private theorem c_77 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (196608) (884736) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_71 c_76
private def t_78 : TwoVarTree := .splitY3 t_66 t_77
private theorem c_78 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (196608) (851968) (65536) (65536) t_78 = true := combine_splitY3 (by decide) c_66 c_77
private def t_79 : TwoVarTree := .splitX2 t_65 t_78
private theorem c_79 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (196608) (851968) (65536) (65536) t_79 = true := combine_splitX2 (by decide) c_65 c_78
private def t_80 : TwoVarTree := .splitX3 t_64 t_79
private theorem c_80 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (131072) (851968) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_64 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (131072) (851968) (131072) (65536) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (131072) (851968) (131072) (65536) t_82 = true := combine_splitY2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitX2 t_55 t_82
private theorem c_83 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (131072) (851968) (131072) (65536) t_83 = true := combine_splitX2 (by decide) c_55 c_82
private def t_84 : TwoVarTree := .splitY2 t_54 t_83
private theorem c_84 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (131072) (851968) (131072) (65536) t_84 = true := combine_splitY2 (by decide) c_54 c_83

def s3_tree_118 : TwoVarTree := t_84
theorem s3_cert_118 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (131072) (851968) (131072) (65536) s3_tree_118 = true := c_84

end DualSmale
