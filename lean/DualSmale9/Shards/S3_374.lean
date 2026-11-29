import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨3,-30⟩ ⟨0,0⟩ 1) (.leaf ⟨64,0⟩ ⟨4,-27⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨3,-26⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨112,-4⟩ ⟨11,-68⟩ ⟨0,0⟩ 5) (.leaf ⟨33,139⟩ ⟨112,2⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨17,-83⟩ ⟨0,0⟩ 4))))
private theorem c_0 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (540672) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨92,0⟩ ⟨0,0⟩ ⟨35,-45⟩ 1) (.leaf ⟨92,-8⟩ ⟨0,0⟩ ⟨110,-129⟩ 2)) (.splitX3 (.leaf ⟨176,-16⟩ ⟨15,-70⟩ ⟨60,-73⟩ 3) (.leaf ⟨65,68⟩ ⟨13,-8⟩ ⟨136,0⟩ 3)))
private theorem c_1 : checkTwoVarTree true (327680) (819200) (65536) (32768) (688128) (573440) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨79,-101⟩ 2) (.splitY3 (.leaf ⟨39,39⟩ ⟨0,0⟩ ⟨116,2⟩ 2) (.leaf ⟨39,32⟩ ⟨0,0⟩ ⟨128,0⟩ 2))) (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨19,-85⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨30,127⟩ ⟨128,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨28,105⟩ ⟨136,-2⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨65,52⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨39,32⟩ ⟨0,0⟩ ⟨128,0⟩ 2))))
private theorem c_2 : checkTwoVarTree true (327680) (884736) (65536) (32768) (688128) (573440) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (573440) (32768) (16384) t_3 = true := combine_splitY2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY3 t_0 t_3
private theorem c_4 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (557056) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨110,4⟩ ⟨0,0⟩ ⟨122,-107⟩ 2) .skip) (.splitX3 (.leaf ⟨68,57⟩ ⟨0,0⟩ ⟨120,-2⟩ 1) (.leaf ⟨71,57⟩ ⟨0,0⟩ ⟨144,0⟩ 2)))
private theorem c_5 : checkTwoVarTree true (327680) (819200) (65536) (32768) (753664) (540672) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨41,38⟩ ⟨0,0⟩ ⟨110,0⟩ 2) (.splitY3 (.leaf ⟨6,5⟩ ⟨0,0⟩ ⟨16,0⟩ 2) (.leafQ3 3))) (.splitX3 (.leaf ⟨68,49⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY3 (.leaf ⟨42,31⟩ ⟨0,0⟩ ⟨96,-2⟩ 2) (.leaf ⟨21,17⟩ ⟨0,0⟩ ⟨56,-2⟩ 2))))
private theorem c_6 : checkTwoVarTree true (327680) (884736) (65536) (32768) (753664) (540672) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (540672) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨41,45⟩ ⟨0,0⟩ ⟨132,16⟩ 2) .skip) (.splitX3 (.leaf ⟨41,43⟩ ⟨0,0⟩ ⟨112,8⟩ 2) (.leaf ⟨42,31⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_8 : checkTwoVarTree true (327680) (819200) (65536) (32768) (753664) (573440) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨41,31⟩ ⟨0,0⟩ ⟨128,-4⟩ 2) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2))) (.splitX3 (.splitY3 (.leaf ⟨41,45⟩ ⟨0,0⟩ ⟨132,16⟩ 2) (.leaf ⟨41,32⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨42,27⟩ ⟨0,0⟩ ⟨120,-16⟩ 2) (.leafQ3 4))))
private theorem c_9 : checkTwoVarTree true (327680) (884736) (65536) (32768) (753664) (573440) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (573440) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_7 t_10
private theorem c_11 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (557056) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitX3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (327680) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitY3 (.leaf ⟨168,-2⟩ ⟨31,-88⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨31,-36⟩ 1) (.splitY3 (.splitX2 (.leafQ3 5) (.leaf ⟨45,108⟩ ⟨128,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨65,61⟩ ⟨0,0⟩ ⟨128,0⟩ 1))))
private theorem c_13 : checkTwoVarTree true (425984) (802816) (32768) (16384) (688128) (557056) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨28,69⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨39,100⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨39,127⟩ ⟨128,4⟩ ⟨34,19⟩ 3) (.leafQ3 3)))) (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 5))
private theorem c_14 : checkTwoVarTree true (425984) (835584) (32768) (16384) (688128) (557056) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (425984) (819200) (32768) (32768) (688128) (557056) (32768) (32768) t_15 = true := combine_splitY2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨112,-2⟩ ⟨57,-117⟩ ⟨0,0⟩ 4) (.leaf ⟨118,-8⟩ ⟨56,-115⟩ ⟨0,0⟩ 2)) (.leaf ⟨49,104⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_16 : checkTwoVarTree true (491520) (819200) (32768) (32768) (688128) (557056) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (458752) (819200) (65536) (32768) (688128) (557056) (32768) (32768) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨45,123⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨33,108⟩ ⟨128,0⟩ ⟨58,28⟩ 6)) (.leaf ⟨128,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 3)) (.leaf ⟨31,103⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨31,104⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨48,6⟩ ⟨35,-71⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨100,-16⟩ ⟨49,-140⟩ ⟨0,0⟩ 4) (.leaf ⟨33,60⟩ ⟨112,0⟩ ⟨0,0⟩ 3)))
private theorem c_18 : checkTwoVarTree true (458752) (884736) (65536) (32768) (688128) (557056) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (557056) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.leaf ⟨126,0⟩ ⟨5,-14⟩ ⟨102,-87⟩ 2) (.leaf ⟨71,61⟩ ⟨0,0⟩ ⟨128,4⟩ 2))
private theorem c_20 : checkTwoVarTree true (425984) (819200) (32768) (32768) (753664) (540672) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨73,127⟩ ⟨128,-8⟩ ⟨0,0⟩ 3) (.leaf ⟨120,-24⟩ ⟨36,-121⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨105,87⟩ ⟨0,0⟩ ⟨128,4⟩ 1) (.splitX2 (.leaf ⟨24,59⟩ ⟨64,4⟩ ⟨0,0⟩ 5) (.leaf ⟨69,130⟩ ⟨144,2⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨128,-16⟩ ⟨6,-14⟩ ⟨93,-92⟩ 1) (.splitX2 (.leafQ3 3) (.leaf ⟨19,53⟩ ⟨64,8⟩ ⟨0,0⟩ 2)))))
private theorem c_21 : checkTwoVarTree true (491520) (819200) (32768) (32768) (753664) (540672) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (458752) (819200) (65536) (32768) (753664) (540672) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨112,-16⟩ ⟨19,-83⟩ ⟨52,-60⟩ 3) (.leaf ⟨120,-16⟩ ⟨29,-125⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨120,-24⟩ ⟨12,-119⟩ ⟨0,0⟩ 4) (.leaf ⟨112,-28⟩ ⟨15,-141⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨71,53⟩ ⟨25,-13⟩ ⟨112,0⟩ 2) (.leaf ⟨21,15⟩ ⟨0,0⟩ ⟨64,0⟩ 2)))
private theorem c_23 : checkTwoVarTree true (425984) (884736) (32768) (32768) (753664) (540672) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨37,-122⟩ ⟨0,0⟩ 4) (.leaf ⟨28,27⟩ ⟨50,-16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨37,90⟩ ⟨136,0⟩ ⟨14,7⟩ 5) (.leaf ⟨29,57⟩ ⟨96,2⟩ ⟨0,0⟩ 2)))
private theorem c_24 : checkTwoVarTree true (491520) (884736) (32768) (32768) (753664) (540672) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (458752) (884736) (65536) (32768) (753664) (540672) (32768) (16384) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY2 t_22 t_25
private theorem c_26 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (540672) (32768) (16384) t_26 = true := combine_splitY2 (by decide) c_22 c_25
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨34,27⟩ ⟨0,0⟩ ⟨64,-4⟩ 1) (.leaf ⟨68,61⟩ ⟨13,-6⟩ ⟨144,2⟩ 2)) (.splitY3 (.leaf ⟨58,47⟩ ⟨0,0⟩ ⟨124,-2⟩ 2) (.leaf ⟨21,20⟩ ⟨0,0⟩ ⟨56,2⟩ 2)))
private theorem c_27 : checkTwoVarTree true (425984) (819200) (32768) (32768) (753664) (573440) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,-8⟩ ⟨59,-121⟩ ⟨11,-11⟩ 4) (.leaf ⟨41,101⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨68,69⟩ ⟨22,-7⟩ ⟨120,8⟩ 3)) (.splitY3 (.leaf ⟨71,44⟩ ⟨0,0⟩ ⟨122,-16⟩ 2) (.leaf ⟨21,18⟩ ⟨0,0⟩ ⟨48,2⟩ 3)))
private theorem c_28 : checkTwoVarTree true (491520) (819200) (32768) (32768) (753664) (573440) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (458752) (819200) (65536) (32768) (753664) (573440) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨38,97⟩ ⟨128,0⟩ ⟨29,14⟩ 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨106,-16⟩ ⟨44,-147⟩ ⟨29,-31⟩ 3))) (.leaf ⟨41,32⟩ ⟨0,0⟩ ⟨128,0⟩ 3))
private theorem c_30 : checkTwoVarTree true (425984) (884736) (32768) (32768) (737280) (573440) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨42,31⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_31 : checkTwoVarTree true (425984) (884736) (32768) (32768) (770048) (573440) (16384) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX3 t_30 t_31
private theorem c_32 : checkTwoVarTree true (425984) (884736) (32768) (32768) (753664) (573440) (32768) (16384) t_32 = true := combine_splitX3 (by decide) c_30 c_31
private def t_33 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨110,-14⟩ ⟨51,-134⟩ ⟨25,-29⟩ 4) (.leaf ⟨33,61⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨112,-16⟩ ⟨43,-120⟩ ⟨40,-46⟩ 4) (.splitX2 (.leafQ3 4) (.leaf ⟨19,60⟩ ⟨108,24⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨21,16⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.leaf ⟨95,75⟩ ⟨165,-69⟩ ⟨80,0⟩ 5))))
private theorem c_33 : checkTwoVarTree true (491520) (884736) (32768) (32768) (753664) (573440) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (458752) (884736) (65536) (32768) (753664) (573440) (32768) (16384) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitY2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (573440) (32768) (16384) t_35 = true := combine_splitY2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitY3 t_26 t_35
private theorem c_36 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (557056) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_26 c_35
private def t_37 : TwoVarTree := .splitX3 t_19 t_36
private theorem c_37 : checkTwoVarTree true (458752) (851968) (65536) (65536) (720896) (557056) (65536) (32768) t_37 = true := combine_splitX3 (by decide) c_19 c_36
private def t_38 : TwoVarTree := .splitX2 t_12 t_37
private theorem c_38 : checkTwoVarTree true (393216) (851968) (131072) (65536) (720896) (557056) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_12 c_37
private def t_39 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨136,4⟩ ⟨7,-84⟩ ⟨0,0⟩ 4) (.leaf ⟨112,0⟩ ⟨11,-82⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨1,144⟩ ⟨112,8⟩ ⟨0,0⟩ 2) (.leaf ⟨128,-8⟩ ⟨7,-121⟩ ⟨0,0⟩ 2)))
private theorem c_39 : checkTwoVarTree true (294912) (950272) (32768) (32768) (688128) (540672) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨4,-41⟩ ⟨0,0⟩ 3) (.leaf ⟨112,-24⟩ ⟨-4,-127⟩ ⟨0,0⟩ 8)) (.splitY3 (.splitY2 (.leaf ⟨39,31⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 2) (.leaf ⟨17,126⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨39,32⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 2)))))
private theorem c_40 : checkTwoVarTree true (294912) (950272) (32768) (32768) (688128) (573440) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (294912) (950272) (32768) (32768) (688128) (557056) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨16,-2⟩ ⟨1,-14⟩ ⟨0,0⟩ 2) (.leaf ⟨5,64⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨122,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 5)) (.leaf ⟨15,107⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 6))
private theorem c_42 : checkTwoVarTree true (360448) (950272) (32768) (32768) (688128) (557056) (32768) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (327680) (950272) (65536) (32768) (688128) (557056) (32768) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨68,2⟩ ⟨9,-72⟩ ⟨0,0⟩ 7) (.leaf ⟨112,-12⟩ ⟨3,-144⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.leaf ⟨10,81⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_44 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (688128) (557056) (32768) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY2 t_43 t_44
private theorem c_45 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (557056) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨41,29⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨41,30⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨42,29⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨24,17⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_46 : checkTwoVarTree true (294912) (950272) (32768) (32768) (753664) (540672) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨22,159⟩ ⟨128,16⟩ ⟨89,81⟩ 4) (.splitX2 (.leafQ3 2) (.leaf ⟨130,-16⟩ ⟨14,-127⟩ ⟨12,-12⟩ 3))) (.splitX2 (.leaf ⟨120,-28⟩ ⟨-3,-114⟩ ⟨0,0⟩ 3) (.leaf ⟨21,112⟩ ⟨128,6⟩ ⟨0,0⟩ 2)))
private theorem c_47 : checkTwoVarTree true (360448) (950272) (32768) (32768) (737280) (540672) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.leaf ⟨42,29⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY2 (.leaf ⟨21,15⟩ ⟨0,0⟩ ⟨64,0⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_48 : checkTwoVarTree true (360448) (950272) (32768) (32768) (770048) (540672) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (360448) (950272) (32768) (32768) (753664) (540672) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (327680) (950272) (65536) (32768) (753664) (540672) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,-36⟩ ⟨-15,-111⟩ ⟨49,-65⟩ 3) (.leaf ⟨12,64⟩ ⟨64,-3⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 3) .skip))) (.splitY2 (.splitX3 (.leaf ⟨112,-16⟩ ⟨9,-144⟩ ⟨0,0⟩ 4) (.splitY3 (.leaf ⟨10,61⟩ ⟨64,-2⟩ ⟨24,18⟩ 6) (.splitX2 (.leafQ3 2) (.leafQ3 2)))) .skip))
private theorem c_51 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (753664) (540672) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitY2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (540672) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_53 : checkTwoVarTree true (294912) (950272) (32768) (32768) (753664) (573440) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leaf ⟨112,-16⟩ ⟨16,-143⟩ ⟨71,-83⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_54 : checkTwoVarTree true (360448) (950272) (32768) (32768) (737280) (573440) (16384) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_55 : checkTwoVarTree true (360448) (950272) (32768) (32768) (770048) (573440) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitX3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (360448) (950272) (32768) (32768) (753664) (573440) (32768) (16384) t_56 = true := combine_splitX3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX2 t_53 t_56
private theorem c_57 : checkTwoVarTree true (327680) (950272) (65536) (32768) (753664) (573440) (32768) (16384) t_57 = true := combine_splitX2 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 2) .skip) (.leafQ3 4)))
private theorem c_58 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (753664) (573440) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨11,90⟩ ⟨128,0⟩ ⟨77,77⟩ 3) (.leaf ⟨4,39⟩ ⟨64,4⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_59 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (753664) (573440) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (753664) (573440) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (573440) (32768) (16384) t_61 = true := combine_splitY2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitY3 t_52 t_61
private theorem c_62 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (557056) (32768) (32768) t_62 = true := combine_splitY3 (by decide) c_52 c_61
private def t_63 : TwoVarTree := .splitX3 t_45 t_62
private theorem c_63 : checkTwoVarTree true (327680) (983040) (65536) (65536) (720896) (557056) (65536) (32768) t_63 = true := combine_splitX3 (by decide) c_45 c_62
private def t_64 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨17,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨19,54⟩ ⟨120,-2⟩ ⟨0,0⟩ 4))
private theorem c_64 : checkTwoVarTree true (425984) (950272) (32768) (32768) (688128) (557056) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨32,111⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitX2 (.leafQ3 3) (.leaf ⟨42,101⟩ ⟨128,-6⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 2) (.leaf ⟨48,-8⟩ ⟨11,-62⟩ ⟨21,-21⟩ 2)))) (.splitX2 (.leaf ⟨21,111⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨28,77⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)))
private theorem c_65 : checkTwoVarTree true (425984) (950272) (32768) (32768) (753664) (540672) (32768) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨104,-22⟩ ⟨15,-142⟩ ⟨67,-86⟩ 3) (.leaf ⟨19,73⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨18,77⟩ ⟨128,0⟩ ⟨0,0⟩ 6))
private theorem c_66 : checkTwoVarTree true (425984) (950272) (32768) (32768) (737280) (573440) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leaf ⟨68,54⟩ ⟨123,-76⟩ ⟨64,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨23,59⟩ ⟨116,-4⟩ ⟨49,30⟩ 3))))
private theorem c_67 : checkTwoVarTree true (425984) (950272) (32768) (32768) (770048) (573440) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (425984) (950272) (32768) (32768) (753664) (573440) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (425984) (950272) (32768) (32768) (753664) (557056) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := .splitX3 t_64 t_69
private theorem c_70 : checkTwoVarTree true (425984) (950272) (32768) (32768) (720896) (557056) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_64 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨23,45⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY3 (.leaf ⟨29,75⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨22,100⟩ ⟨192,32⟩ ⟨29,25⟩ 4) (.leaf ⟨18,61⟩ ⟨128,4⟩ ⟨0,0⟩ 3))) (.leaf ⟨21,46⟩ ⟨124,8⟩ ⟨0,0⟩ 5))) .skip)
private theorem c_71 : checkTwoVarTree true (491520) (950272) (32768) (32768) (720896) (557056) (65536) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (458752) (950272) (65536) (32768) (720896) (557056) (65536) (32768) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .skip
private theorem c_73 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (720896) (557056) (65536) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitY2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (458752) (983040) (65536) (65536) (720896) (557056) (65536) (32768) t_74 = true := combine_splitY2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := .splitX2 t_63 t_74
private theorem c_75 : checkTwoVarTree true (393216) (983040) (131072) (65536) (720896) (557056) (65536) (32768) t_75 = true := combine_splitX2 (by decide) c_63 c_74
private def t_76 : TwoVarTree := .splitY2 t_38 t_75
private theorem c_76 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (557056) (65536) (32768) t_76 = true := combine_splitY2 (by decide) c_38 c_75

def s3_tree_374 : TwoVarTree := t_76
theorem s3_cert_374 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (557056) (65536) (32768) s3_tree_374 = true := c_76

end DualSmale
