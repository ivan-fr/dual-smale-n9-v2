import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨102,0⟩ ⟨0,0⟩ ⟨55,-116⟩ 6) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 2)))))
private theorem c_0 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (557056) (688128) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨116,-14⟩ ⟨0,0⟩ ⟨54,-135⟩ 4) (.leaf ⟨25,85⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX3 (.leaf ⟨60,113⟩ ⟨0,0⟩ ⟨162,0⟩ 4) (.leaf ⟨28,85⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨104,-2⟩ ⟨0,0⟩ ⟨62,-135⟩ 7) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨52,-117⟩ 2)) (.splitX3 (.leaf ⟨110,-8⟩ ⟨0,0⟩ ⟨58,-151⟩ 8) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨27,-58⟩ 2))))
private theorem c_1 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (622592) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-121⟩ 2) (.splitY3 (.leaf ⟨29,40⟩ ⟨1,0⟩ ⟨218,14⟩ 3) (.leaf ⟨27,57⟩ ⟨0,0⟩ ⟨136,0⟩ 4))) (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨11,-30⟩ 2) (.leaf ⟨29,49⟩ ⟨1,0⟩ ⟨218,18⟩ 4)))
private theorem c_2 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (622592) (704512) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨30,85⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨29,55⟩ ⟨0,0⟩ ⟨136,-12⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,-120⟩ 3) (.splitY3 (.leaf ⟨7,28⟩ ⟨0,0⟩ ⟨64,12⟩ 4) (.leaf ⟨18,30⟩ ⟨1,-1⟩ ⟨218,24⟩ 3))))
private theorem c_3 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (622592) (704512) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (622592) (704512) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (622592) (688128) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX3 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (589824) (688128) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitX3 (.leaf ⟨112,-24⟩ ⟨0,0⟩ ⟨35,-143⟩ 6) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 2)) (.splitX3 (.leaf ⟨108,-16⟩ ⟨0,0⟩ ⟨41,-139⟩ 7) .skip))))
private theorem c_7 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (557056) (688128) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨57,110⟩ ⟨0,0⟩ ⟨160,0⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨41,78⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨15,44⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.splitX3 (.leaf ⟨43,79⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip))) (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨47,-119⟩ 3) .skip) .skip)))
private theorem c_8 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (622592) (688128) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (589824) (688128) (65536) (32768) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (589824) (688128) (65536) (32768) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_11 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (671744) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨27,-58⟩ 3) (.leaf ⟨41,81⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitX3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,-31⟩ 2) (.leaf ⟨42,81⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_12 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (557056) (704512) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨28,81⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨14,41⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 3)) (.splitX3 (.leaf ⟨29,82⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 3)))
private theorem c_13 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (557056) (704512) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (704512) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitY3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (688128) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨37,79⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY3 (.leaf ⟨17,26⟩ ⟨0,0⟩ ⟨64,-6⟩ 3) (.leaf ⟨31,54⟩ ⟨0,0⟩ ⟨144,-4⟩ 4))) (.splitX3 (.leaf ⟨39,79⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨80,4⟩ ⟨0,0⟩ ⟨87,-148⟩ 3) (.leaf ⟨18,29⟩ ⟨1,-1⟩ ⟨206,10⟩ 3))))
private theorem c_16 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (622592) (671744) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨37,81⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨17,53⟩ ⟨0,0⟩ ⟨132,20⟩ 4) (.leaf ⟨16,21⟩ ⟨2,-3⟩ ⟨218,14⟩ 5))) (.splitX3 (.leaf ⟨39,81⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨18,53⟩ ⟨0,0⟩ ⟨138,18⟩ 4) (.leaf ⟨9,21⟩ ⟨1,-1⟩ ⟨186,38⟩ 5))))
private theorem c_17 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (622592) (671744) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (671744) (32768) (16384) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨23,56⟩ ⟨0,0⟩ ⟨128,-2⟩ 4) (.leaf ⟨18,43⟩ ⟨0,0⟩ ⟨114,-6⟩ 7)) (.splitY3 (.leaf ⟨13,56⟩ ⟨0,0⟩ ⟨144,32⟩ 5) (.leaf ⟨16,17⟩ ⟨1,-1⟩ ⟨218,-22⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨17,26⟩ ⟨1,-1⟩ ⟨218,4⟩ 6) (.leaf ⟨19,44⟩ ⟨0,0⟩ ⟨120,-8⟩ 8)) (.splitY3 (.leaf ⟨12,41⟩ ⟨0,0⟩ ⟨112,16⟩ 5) (.leaf ⟨16,22⟩ ⟨1,-1⟩ ⟨218,0⟩ 3))))
private theorem c_19 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (622592) (704512) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,58⟩ ⟨0,0⟩ ⟨156,0⟩ 6) (.splitY2 (.leaf ⟨9,30⟩ ⟨0,0⟩ ⟨86,6⟩ 5) (.leaf ⟨11,11⟩ ⟨1,-1⟩ ⟨204,-30⟩ 5))) (.splitY3 (.leaf ⟨17,12⟩ ⟨1,-1⟩ ⟨218,-60⟩ 4) (.leaf ⟨9,11⟩ ⟨1,-1⟩ ⟨202,14⟩ 6)))
private theorem c_20 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (622592) (704512) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨11,29⟩ ⟨0,0⟩ ⟨80,0⟩ 6) (.splitY2 (.leaf ⟨7,18⟩ ⟨1,-1⟩ ⟨194,38⟩ 5) (.splitX2 (.leaf ⟨12,20⟩ ⟨2,-3⟩ ⟨216,16⟩ 2) (.leaf ⟨12,21⟩ ⟨0,-1⟩ ⟨140,-24⟩ 5)))) (.splitY3 (.leaf ⟨7,19⟩ ⟨1,-1⟩ ⟨202,48⟩ 6) (.leafQ3 4)))
private theorem c_21 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (622592) (704512) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (622592) (704512) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (704512) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY3 t_18 t_23
private theorem c_24 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (688128) (32768) (32768) t_24 = true := combine_splitY3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .splitX3 t_15 t_24
private theorem c_25 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_15 c_24
private def t_26 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨5,-14⟩ 3)
private theorem c_26 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (557056) (671744) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,-123⟩ 2) (.leaf ⟨5,22⟩ ⟨0,0⟩ ⟨32,0⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 2) (.leaf ⟨22,89⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_27 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (557056) (704512) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨31,83⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 3)) (.splitX3 (.leaf ⟨33,84⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨30,55⟩ ⟨0,0⟩ ⟨144,-8⟩ 4) (.leaf ⟨10,57⟩ ⟨0,0⟩ ⟨144,22⟩ 5))))
private theorem c_28 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (557056) (704512) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitY2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (557056) (704512) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY3 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (557056) (688128) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_26 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨41,80⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨80,8⟩ ⟨0,0⟩ ⟨101,-147⟩ 3) (.leaf ⟨18,31⟩ ⟨1,-1⟩ ⟨206,34⟩ 3))) (.splitX3 (.leaf ⟨42,81⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨35,-65⟩ 3) (.leaf ⟨18,55⟩ ⟨0,0⟩ ⟨144,32⟩ 4))))
private theorem c_31 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (622592) (671744) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨25,-59⟩ 2) (.splitY3 (.leaf ⟨18,25⟩ ⟨1,-1⟩ ⟨180,0⟩ 2) (.splitY2 (.leaf ⟨13,39⟩ ⟨0,0⟩ ⟨112,16⟩ 4) (.leafQ3 5))))
private theorem c_32 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (622592) (671744) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨52,-117⟩ 2) (.splitY3 (.leaf ⟨18,27⟩ ⟨0,0⟩ ⟨88,-8⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨20,17⟩ ⟨0,-1⟩ ⟨200,-52⟩ 4) (.leaf ⟨20,17⟩ ⟨0,-1⟩ ⟨208,-40⟩ 4)) (.leafQ3 4))))
private theorem c_33 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (622592) (671744) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (622592) (671744) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_31 t_34
private theorem c_35 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (622592) (671744) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨17,29⟩ ⟨1,-1⟩ ⟨200,16⟩ 3) (.leaf ⟨21,60⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨13,41⟩ ⟨0,0⟩ ⟨116,16⟩ 5) (.splitY2 (.leaf ⟨17,27⟩ ⟨1,-1⟩ ⟨218,20⟩ 2) (.leafQ3 3)))) (.splitX3 (.splitY3 (.leaf ⟨8,19⟩ ⟨0,0⟩ ⟨48,0⟩ 4) (.leaf ⟨11,30⟩ ⟨0,0⟩ ⟨64,0⟩ 3)) (.splitY3 (.splitY2 .skip (.leafQ3 5)) .skip)))
private theorem c_36 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (622592) (704512) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨23,42⟩ ⟨0,0⟩ ⟨128,-16⟩ 7) (.splitY2 (.splitX2 (.leaf ⟨14,20⟩ ⟨0,-1⟩ ⟨154,-32⟩ 4) (.leaf ⟨13,20⟩ ⟨0,-1⟩ ⟨168,-32⟩ 4)) (.splitX2 (.leaf ⟨12,21⟩ ⟨0,-1⟩ ⟨154,-24⟩ 5) (.leaf ⟨13,21⟩ ⟨0,-1⟩ ⟨176,-36⟩ 4)))) (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_37 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (622592) (704512) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨12,29⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨15,18⟩ ⟨0,-1⟩ ⟨184,-40⟩ 4) (.leaf ⟨13,13⟩ ⟨0,-1⟩ ⟨176,-32⟩ 3)) (.leafQ3 5))) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_38 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (622592) (704512) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (622592) (704512) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (622592) (704512) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY3 t_35 t_40
private theorem c_41 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (622592) (688128) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_35 c_40
private def t_42 : TwoVarTree := .splitX3 t_30 t_41
private theorem c_42 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_30 c_41
private def t_43 : TwoVarTree := .splitX2 t_25 t_42
private theorem c_43 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (589824) (688128) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_25 c_42
private def t_44 : TwoVarTree := .splitY2 t_10 t_43
private theorem c_44 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (589824) (688128) (65536) (32768) t_44 = true := combine_splitY2 (by decide) c_10 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,-125⟩ 2) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,-31⟩ 4)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨34,-123⟩ 4)))
private theorem c_45 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (557056) (737280) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-125⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 2) (.leaf ⟨9,29⟩ ⟨0,0⟩ ⟨64,-6⟩ 5))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 2) (.splitY3 (.leaf ⟨16,30⟩ ⟨1,-1⟩ ⟨212,4⟩ 4) (.leaf ⟨16,23⟩ ⟨1,-1⟩ ⟨218,-2⟩ 4))))
private theorem c_46 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (557056) (737280) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (557056) (737280) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨16,75⟩ ⟨0,0⟩ ⟨144,4⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨9,59⟩ ⟨0,0⟩ ⟨128,0⟩ 5))) (.splitY3 (.leaf ⟨20,59⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨17,62⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨14,31⟩ ⟨1,-1⟩ ⟨218,24⟩ 6) .skip) .skip))
private theorem c_48 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (557056) (770048) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨10,61⟩ ⟨0,0⟩ ⟨130,0⟩ 6) (.leaf ⟨25,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨19,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 5) (.leaf ⟨6,15⟩ ⟨1,-1⟩ ⟨218,46⟩ 4)))))
private theorem c_49 : checkTwoVarTree true (-753664) (622592) (32768) (32768) (557056) (770048) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨12,61⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.leaf ⟨13,30⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitX2 (.leaf ⟨13,16⟩ ⟨0,-1⟩ ⟨148,-72⟩ 4) (.leaf ⟨8,8⟩ ⟨0,-1⟩ ⟨130,-36⟩ 5)))) (.splitY3 (.leaf ⟨8,21⟩ ⟨1,-1⟩ ⟨214,52⟩ 8) (.leaf ⟨11,22⟩ ⟨1,0⟩ ⟨218,8⟩ 4)))
private theorem c_50 : checkTwoVarTree true (-688128) (622592) (32768) (32768) (557056) (770048) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (557056) (770048) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (557056) (770048) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY3 t_47 t_52
private theorem c_53 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (557056) (753664) (32768) (32768) t_53 = true := combine_splitY3 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,15⟩ ⟨0,0⟩ ⟨32,3⟩ 6) (.leaf ⟨15,29⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitY3 (.leaf ⟨24,59⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨9,29⟩ ⟨1,0⟩ ⟨218,82⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨17,60⟩ ⟨0,0⟩ ⟨132,12⟩ 6) .skip) .skip))
private theorem c_54 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (622592) (737280) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨16,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨18,23⟩ ⟨1,0⟩ ⟨218,-28⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨17,26⟩ ⟨1,-1⟩ ⟨218,12⟩ 4) (.leaf ⟨8,27⟩ ⟨1,-1⟩ ⟨214,50⟩ 4)) (.splitY3 (.leaf ⟨17,26⟩ ⟨1,-1⟩ ⟨218,14⟩ 3) (.leaf ⟨8,27⟩ ⟨1,-1⟩ ⟨214,54⟩ 3))))
private theorem c_55 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (622592) (737280) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (622592) (737280) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨17,28⟩ ⟨1,0⟩ ⟨218,2⟩ 3) (.leaf ⟨15,21⟩ ⟨1,0⟩ ⟨218,12⟩ 3)) (.splitY3 (.leaf ⟨11,23⟩ ⟨1,0⟩ ⟨218,68⟩ 3) .skip)) .skip)
private theorem c_57 : checkTwoVarTree true (-720896) (557056) (65536) (32768) (622592) (770048) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨16,18⟩ ⟨1,-1⟩ ⟨218,-38⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3) (.leaf ⟨6,15⟩ ⟨1,-1⟩ ⟨218,42⟩ 4))) (.splitY3 (.leaf ⟨9,18⟩ ⟨1,-1⟩ ⟨218,34⟩ 4) (.leaf ⟨6,15⟩ ⟨1,-1⟩ ⟨218,58⟩ 5))) (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨4,21⟩ ⟨1,-1⟩ ⟨212,88⟩ 6)) (.splitY2 .skip (.leafQ3 3))) .skip))
private theorem c_58 : checkTwoVarTree true (-720896) (622592) (65536) (32768) (622592) (770048) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (622592) (770048) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (622592) (753664) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitX3 t_53 t_60
private theorem c_61 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (589824) (753664) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_53 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,-62⟩ 2) (.splitY3 (.leaf ⟨26,57⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨2,59⟩ ⟨0,0⟩ ⟨128,38⟩ 8))) .skip)) (.splitY2 .skip (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨13,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) .skip) .skip))) .skip)
private theorem c_62 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (589824) (753664) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitX2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (589824) (753664) (65536) (32768) t_63 = true := combine_splitX2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨21,87⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY3 (.leaf ⟨24,57⟩ ⟨0,0⟩ ⟨136,-12⟩ 5) (.leaf ⟨21,59⟩ ⟨0,0⟩ ⟨128,0⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 4) (.splitY3 (.leaf ⟨13,22⟩ ⟨1,-2⟩ ⟨218,4⟩ 6) (.leaf ⟨22,59⟩ ⟨0,0⟩ ⟨128,0⟩ 3))))
private theorem c_64 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (557056) (737280) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨80,0⟩ ⟨0,0⟩ ⟨44,-171⟩ 5) (.leaf ⟨12,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨23,58⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨11,12⟩ ⟨1,-1⟩ ⟨212,-76⟩ 8)))
private theorem c_65 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (557056) (737280) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨8,18⟩ ⟨2,-3⟩ ⟨210,40⟩ 3) (.leaf ⟨6,15⟩ ⟨2,-3⟩ ⟨214,60⟩ 4)) (.splitY3 (.leaf ⟨12,29⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨5,13⟩ ⟨1,-1⟩ ⟨200,36⟩ 4) (.leafQ3 4)) (.leaf ⟨4,8⟩ ⟨1,-1⟩ ⟨208,12⟩ 8))))
private theorem c_66 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (557056) (737280) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (557056) (737280) (32768) (16384) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitY2 t_64 t_67
private theorem c_68 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (737280) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitY3 (.leaf ⟨5,31⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨17,34⟩ ⟨0,-1⟩ ⟨166,-58⟩ 5) (.splitX3 (.leaf ⟨5,12⟩ ⟨1,-2⟩ ⟨216,38⟩ 3) (.leaf ⟨5,12⟩ ⟨1,-2⟩ ⟨214,50⟩ 3))) (.splitX2 (.leafQ3 5) (.leafQ3 5))))
private theorem c_69 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (540672) (770048) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.leaf ⟨11,13⟩ ⟨1,-1⟩ ⟨218,-38⟩ 4) (.splitY2 (.leaf ⟨4,9⟩ ⟨1,-1⟩ ⟨210,32⟩ 7) (.leaf ⟨5,9⟩ ⟨1,-1⟩ ⟨198,38⟩ 5)))
private theorem c_70 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (573440) (770048) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (557056) (770048) (32768) (16384) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.leaf ⟨6,31⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨15,28⟩ ⟨0,-1⟩ ⟨178,-58⟩ 5) (.leaf ⟨11,20⟩ ⟨0,-1⟩ ⟨164,-44⟩ 4)) (.splitX2 (.leaf ⟨7,11⟩ ⟨0,-1⟩ ⟨124,-34⟩ 4) (.leaf ⟨4,14⟩ ⟨1,-2⟩ ⟨214,60⟩ 3))))
private theorem c_72 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (540672) (770048) (16384) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨6,15⟩ ⟨1,-1⟩ ⟨212,56⟩ 4) (.leaf ⟨12,19⟩ ⟨0,-1⟩ ⟨166,-44⟩ 5)) (.leaf ⟨12,11⟩ ⟨0,-1⟩ ⟨152,-76⟩ 7)) (.splitY2 (.leafQ3 5) (.leafQ3 3)))
private theorem c_73 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (573440) (770048) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX3 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (557056) (770048) (32768) (16384) t_74 = true := combine_splitX3 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_71 t_74
private theorem c_75 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (557056) (770048) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_71 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨18,34⟩ ⟨0,-1⟩ ⟨162,-56⟩ 5) (.leaf ⟨8,36⟩ ⟨0,-1⟩ ⟨146,-8⟩ 8)) (.splitX2 .skip (.leaf ⟨4,6⟩ ⟨0,-1⟩ ⟨80,-17⟩ 6))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_76 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (540672) (770048) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))
private theorem c_77 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (573440) (770048) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (557056) (770048) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨3,7⟩ ⟨1,-1⟩ ⟨150,48⟩ 4) (.leaf ⟨3,11⟩ ⟨1,-2⟩ ⟨202,64⟩ 7)) (.splitX2 (.leaf ⟨3,3⟩ ⟨0,-1⟩ ⟨85,-23⟩ 5) (.leaf ⟨3,13⟩ ⟨2,-3⟩ ⟨212,74⟩ 2))) (.splitY2 (.leafQ3 6) (.leaf ⟨2,5⟩ ⟨1,-1⟩ ⟨148,60⟩ 5)))
private theorem c_79 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (540672) (770048) (16384) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))
private theorem c_80 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (573440) (770048) (16384) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX3 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (557056) (770048) (32768) (16384) t_81 = true := combine_splitX3 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitX2 t_78 t_81
private theorem c_82 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (557056) (770048) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitY2 t_75 t_82
private theorem c_83 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (770048) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_75 c_82
private def t_84 : TwoVarTree := .splitY3 t_68 t_83
private theorem c_84 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (557056) (753664) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_68 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨19,14⟩ ⟨1,-1⟩ ⟨218,-76⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨9,14⟩ ⟨1,-1⟩ ⟨218,12⟩ 4) (.leaf ⟨8,15⟩ ⟨1,-1⟩ ⟨212,40⟩ 4)) (.leaf ⟨7,12⟩ ⟨1,-1⟩ ⟨194,26⟩ 5))) (.splitY3 (.leafQ3 5) (.leaf ⟨9,13⟩ ⟨1,-1⟩ ⟨218,26⟩ 4)))
private theorem c_85 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (622592) (737280) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨8,19⟩ ⟨1,-1⟩ ⟨200,52⟩ 4) (.leaf ⟨8,21⟩ ⟨1,-1⟩ ⟨212,72⟩ 4)) (.splitX2 (.leaf ⟨8,16⟩ ⟨1,-1⟩ ⟨208,46⟩ 4) (.leaf ⟨17,17⟩ ⟨0,-1⟩ ⟨166,-72⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨4,19⟩ ⟨1,-1⟩ ⟨204,72⟩ 4) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_86 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (606208) (737280) (16384) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.leaf ⟨9,19⟩ ⟨1,-1⟩ ⟨214,48⟩ 4) (.leaf ⟨4,19⟩ ⟨1,-1⟩ ⟨212,74⟩ 4))
private theorem c_87 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (638976) (737280) (16384) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX3 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (622592) (737280) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitX2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (622592) (737280) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨8,12⟩ ⟨1,-1⟩ ⟨198,10⟩ 6) (.leafQ3 4)) (.leafQ3 4)) (.leafQ3 5)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 6) (.leafQ3 3)) (.leafQ3 4)) (.leafQ3 4)))
private theorem c_90 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (622592) (737280) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (737280) (32768) (16384) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨7,12⟩ ⟨1,-1⟩ ⟨218,30⟩ 6) (.leaf ⟨4,10⟩ ⟨1,-1⟩ ⟨170,46⟩ 4)) (.leaf ⟨11,11⟩ ⟨1,-1⟩ ⟨218,-34⟩ 6)) (.splitX3 (.splitY3 (.leafQ3 5) (.leaf ⟨9,15⟩ ⟨1,-2⟩ ⟨218,22⟩ 3)) (.leafQ3 3)))
private theorem c_92 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (622592) (770048) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_93 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (622592) (770048) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (770048) (32768) (16384) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := .splitY3 t_91 t_94
private theorem c_95 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (622592) (753664) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_91 c_94
private def t_96 : TwoVarTree := .splitX3 t_84 t_95
private theorem c_96 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_96 = true := combine_splitX3 (by decide) c_84 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨9,29⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨15,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨13,29⟩ ⟨0,0⟩ ⟨72,-12⟩ 5) (.leaf ⟨6,15⟩ ⟨0,0⟩ ⟨32,0⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨19,58⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨17,60⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨5,58⟩ ⟨0,0⟩ ⟨136,36⟩ 6) (.leaf ⟨15,22⟩ ⟨1,-1⟩ ⟨218,0⟩ 3))))
private theorem c_97 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (557056) (737280) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨17,59⟩ ⟨0,0⟩ ⟨144,-8⟩ 5) (.leaf ⟨15,61⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨-3,58⟩ ⟨0,0⟩ ⟨144,54⟩ 5) (.splitX2 (.leaf ⟨15,19⟩ ⟨0,-1⟩ ⟨160,-52⟩ 5) (.leaf ⟨15,17⟩ ⟨0,-1⟩ ⟨166,-58⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨7,10⟩ ⟨0,-1⟩ ⟨136,-24⟩ 6) (.leaf ⟨7,8⟩ ⟨0,-1⟩ ⟨142,-22⟩ 5)) (.leafQ3 5))))
private theorem c_98 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (557056) (737280) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨19,59⟩ ⟨0,0⟩ ⟨152,-8⟩ 7) (.leaf ⟨10,17⟩ ⟨1,-2⟩ ⟨212,6⟩ 3)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨6,9⟩ ⟨0,-1⟩ ⟨120,0⟩ 8) (.leaf ⟨16,19⟩ ⟨0,-1⟩ ⟨190,-50⟩ 4)) (.leaf ⟨16,18⟩ ⟨1,-2⟩ ⟨218,-40⟩ 2)) (.splitY2 (.leaf ⟨15,13⟩ ⟨0,-1⟩ ⟨184,-84⟩ 5) (.leaf ⟨7,17⟩ ⟨0,-2⟩ ⟨186,4⟩ 3))))
private theorem c_99 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (557056) (737280) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (557056) (737280) (32768) (16384) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := .splitY2 t_97 t_100
private theorem c_101 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (557056) (737280) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_97 c_100
private def t_102 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨13,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨8,21⟩ ⟨0,-1⟩ ⟨166,-20⟩ 4) .skip) (.splitX2 (.leaf ⟨3,5⟩ ⟨0,-1⟩ ⟨102,2⟩ 6) (.leaf ⟨3,7⟩ ⟨0,-1⟩ ⟨124,4⟩ 5)))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,13⟩ ⟨0,-1⟩ ⟨176,-76⟩ 4) .skip) (.leaf ⟨13,13⟩ ⟨0,-1⟩ ⟨180,-80⟩ 5)) (.splitY2 .skip (.leafQ3 3)))) (.splitX3 (.splitY3 (.leaf ⟨9,22⟩ ⟨1,-1⟩ ⟨218,18⟩ 3) .skip) .skip))
private theorem c_102 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (557056) (770048) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨3,13⟩ ⟨1,-2⟩ ⟨214,74⟩ 4) (.leafQ3 7)) (.splitX2 (.leaf ⟨3,11⟩ ⟨1,-3⟩ ⟨208,60⟩ 3) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.leafQ3 3)))
private theorem c_103 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (540672) (770048) (16384) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))
private theorem c_104 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (573440) (770048) (16384) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitX3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (557056) (770048) (32768) (16384) t_105 = true := combine_splitX3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨7,16⟩ ⟨0,-2⟩ ⟨186,-6⟩ 3) (.splitY2 (.leafQ3 4) (.leaf ⟨9,13⟩ ⟨1,-2⟩ ⟨218,-28⟩ 2))) (.splitY3 (.leaf ⟨7,16⟩ ⟨0,-2⟩ ⟨202,4⟩ 3) (.leafQ3 3)))
private theorem c_106 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (557056) (770048) (32768) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (557056) (770048) (32768) (16384) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitY2 t_102 t_107
private theorem c_108 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (557056) (770048) (32768) (16384) t_108 = true := combine_splitY2 (by decide) c_102 c_107
private def t_109 : TwoVarTree := .splitY3 t_101 t_108
private theorem c_109 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (557056) (753664) (32768) (32768) t_109 = true := combine_splitY3 (by decide) c_101 c_108
private def t_110 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨8,27⟩ ⟨1,-1⟩ ⟨212,52⟩ 3) .skip) (.splitX2 (.leaf ⟨8,9⟩ ⟨0,-1⟩ ⟨124,-16⟩ 8) (.leaf ⟨0,0⟩ ⟨0,-1⟩ ⟨64,0⟩ 5))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 4))) (.splitY3 (.leafQ3 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨12,13⟩ ⟨0,-1⟩ ⟨154,-16⟩ 6) .skip) .skip))
private theorem c_110 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (622592) (737280) (32768) (16384) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,17⟩ ⟨1,-1⟩ ⟨214,30⟩ 3) (.leafQ3 4)) (.leafQ3 4)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_111 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (622592) (737280) (32768) (16384) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (622592) (737280) (32768) (16384) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) .skip) .skip) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 2))))
private theorem c_113 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (622592) (770048) (32768) (16384) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitY3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (622592) (753664) (32768) (32768) t_114 = true := combine_splitY3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitX3 t_109 t_114
private theorem c_115 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_115 = true := combine_splitX3 (by decide) c_109 c_114
private def t_116 : TwoVarTree := .splitX2 t_96 t_115
private theorem c_116 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (589824) (753664) (65536) (32768) t_116 = true := combine_splitX2 (by decide) c_96 c_115
private def t_117 : TwoVarTree := .splitY2 t_63 t_116
private theorem c_117 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (589824) (753664) (65536) (32768) t_117 = true := combine_splitY2 (by decide) c_63 c_116
private def t_118 : TwoVarTree := .splitY3 t_44 t_117
private theorem c_118 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (589824) (720896) (65536) (65536) t_118 = true := combine_splitY3 (by decide) c_44 c_117

def s3_tree_143 : TwoVarTree := t_118
theorem s3_cert_143 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (589824) (720896) (65536) (65536) s3_tree_143 = true := c_118

end DualSmale
