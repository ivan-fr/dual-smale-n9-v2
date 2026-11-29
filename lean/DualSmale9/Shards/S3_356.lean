import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 2) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨37,94⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,-123⟩ 3)) (.splitY3 (.leaf ⟨7,16⟩ ⟨0,0⟩ ⟨32,0⟩ 8) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨17,55⟩ ⟨0,0⟩ ⟨136,24⟩ 5)))))))
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (425984) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨35,43⟩ ⟨128,2⟩ ⟨16,-5⟩ 2))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨35,37⟩ ⟨112,-2⟩ ⟨38,-14⟩ 2) .skip)))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨15,56⟩ ⟨0,0⟩ ⟨148,22⟩ 4) .skip))) .skip))))
private theorem c_1 : checkTwoVarTree true (589824) (589824) (65536) (65536) (425984) (835584) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY3 t_0 t_1
private theorem c_2 : checkTwoVarTree true (589824) (589824) (65536) (65536) (425984) (819200) (32768) (32768) t_2 = true := combine_splitY3 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨16,33⟩ ⟨0,0⟩ ⟨76,2⟩ 4) (.splitY2 .skip (.leaf ⟨18,41⟩ ⟨0,0⟩ ⟨112,4⟩ 3))) .skip))) .skip)
private theorem c_3 : checkTwoVarTree true (589824) (589824) (65536) (65536) (491520) (819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (589824) (589824) (65536) (65536) (458752) (819200) (65536) (32768) t_4 = true := combine_splitX3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨85,-96⟩ ⟨0,0⟩ 2)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨46,-119⟩ 8) (.splitY2 (.splitX2 .skip (.leaf ⟨61,121⟩ ⟨0,0⟩ ⟨128,-16⟩ 5)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 3)))) (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-83⟩ 4) (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨64,-16⟩ ⟨38,-60⟩ ⟨9,-65⟩ 6))))) (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 5) .skip))))
private theorem c_5 : checkTwoVarTree true (688128) (557056) (32768) (32768) (425984) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨52,-117⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,-123⟩ 3)) (.splitY3 (.leaf ⟨47,80⟩ ⟨0,0⟩ ⟨128,-2⟩ 4) .skip)) .skip)
private theorem c_6 : checkTwoVarTree true (688128) (557056) (32768) (32768) (491520) (819200) (32768) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (688128) (557056) (32768) (32768) (458752) (819200) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨95,92⟩ ⟨132,6⟩ ⟨13,-5⟩ 1) (.splitX3 (.leaf ⟨68,73⟩ ⟨128,8⟩ ⟨21,-8⟩ 2) (.leaf ⟨68,55⟩ ⟨128,-4⟩ ⟨15,-8⟩ 4))) (.leaf ⟨71,55⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_8 : checkTwoVarTree true (753664) (540672) (32768) (16384) (425984) (819200) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨116,-16⟩ ⟨11,-11⟩ ⟨29,-83⟩ 2) (.leaf ⟨104,75⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨124,-14⟩ ⟨11,-11⟩ ⟨51,-119⟩ 6)) (.splitX3 (.splitX2 .skip (.leaf ⟨71,61⟩ ⟨128,4⟩ ⟨21,-8⟩ 3)) (.splitX2 .skip (.splitY3 (.leaf ⟨128,-16⟩ ⟨23,-23⟩ ⟨48,-135⟩ 4) .skip))))
private theorem c_9 : checkTwoVarTree true (753664) (540672) (32768) (16384) (491520) (819200) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX3 t_8 t_9
private theorem c_10 : checkTwoVarTree true (753664) (540672) (32768) (16384) (458752) (819200) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_8 c_9
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨41,49⟩ ⟨112,20⟩ ⟨0,0⟩ 7) (.leaf ⟨41,46⟩ ⟨116,16⟩ ⟨0,0⟩ 3)) (.leaf ⟨71,44⟩ ⟨120,-16⟩ ⟨11,-8⟩ 4))
private theorem c_11 : checkTwoVarTree true (753664) (573440) (32768) (16384) (425984) (819200) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨17,16⟩ ⟨32,0⟩ ⟨0,0⟩ 1) (.leaf ⟨34,36⟩ ⟨64,5⟩ ⟨9,-3⟩ 2)) (.leaf ⟨71,56⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_12 : checkTwoVarTree true (753664) (573440) (32768) (16384) (491520) (802816) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨128,-16⟩ ⟨43,-49⟩ ⟨49,-140⟩ 3) (.splitX3 (.leaf ⟨34,85⟩ ⟨28,16⟩ ⟨128,-2⟩ 4) .skip)) (.leaf ⟨42,39⟩ ⟨104,4⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX2 (.leaf ⟨89,79⟩ ⟨80,0⟩ ⟨126,-47⟩ 2) (.leaf ⟨58,47⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 .skip (.splitX3 (.leaf ⟨45,86⟩ ⟨29,12⟩ ⟨144,2⟩ 3) (.leaf ⟨31,62⟩ ⟨0,0⟩ ⟨126,4⟩ 5)))))
private theorem c_13 : checkTwoVarTree true (753664) (573440) (32768) (16384) (491520) (835584) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (753664) (573440) (32768) (16384) (491520) (819200) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (753664) (573440) (32768) (16384) (458752) (819200) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .splitY2 t_10 t_15
private theorem c_16 : checkTwoVarTree true (753664) (557056) (32768) (32768) (458752) (819200) (65536) (32768) t_16 = true := combine_splitY2 (by decide) c_10 c_15
private def t_17 : TwoVarTree := .splitX2 t_7 t_16
private theorem c_17 : checkTwoVarTree true (720896) (557056) (65536) (32768) (458752) (819200) (65536) (32768) t_17 = true := combine_splitX2 (by decide) c_7 c_16
private def t_18 : TwoVarTree := (.splitY3 (.leaf ⟨62,55⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitY2 (.splitX2 .skip (.leaf ⟨37,41⟩ ⟨128,2⟩ ⟨0,0⟩ 2)) (.leaf ⟨37,34⟩ ⟨112,-8⟩ ⟨14,-6⟩ 2)) (.splitY3 (.leaf ⟨37,53⟩ ⟨124,20⟩ ⟨22,-4⟩ 3) .skip)))
private theorem c_18 : checkTwoVarTree true (671744) (606208) (16384) (16384) (425984) (819200) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨65,59⟩ ⟨128,-8⟩ ⟨14,-6⟩ 1) (.splitX3 (.leaf ⟨39,47⟩ ⟨132,16⟩ ⟨0,0⟩ 1) (.leaf ⟨39,41⟩ ⟨128,4⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨65,62⟩ ⟨128,0⟩ ⟨29,-13⟩ 1) (.leaf ⟨39,34⟩ ⟨128,-6⟩ ⟨0,0⟩ 4)))
private theorem c_19 : checkTwoVarTree true (704512) (606208) (16384) (16384) (425984) (819200) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (688128) (606208) (32768) (16384) (425984) (819200) (32768) (32768) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨45,68⟩ ⟨0,0⟩ ⟨128,-16⟩ 3) (.leaf ⟨26,65⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.leaf ⟨16,33⟩ ⟨0,0⟩ ⟨64,8⟩ 2) (.leaf ⟨30,69⟩ ⟨9,5⟩ ⟨144,24⟩ 3))) (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨25,65⟩ ⟨14,7⟩ ⟨128,12⟩ 8)) .skip) .skip))
private theorem c_21 : checkTwoVarTree true (688128) (606208) (32768) (16384) (491520) (819200) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (688128) (606208) (32768) (16384) (458752) (819200) (65536) (32768) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨37,49⟩ ⟨128,14⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨37,39⟩ ⟨128,2⟩ ⟨16,-6⟩ 2) (.splitY3 (.leaf ⟨14,32⟩ ⟨11,4⟩ ⟨72,0⟩ 5) (.leaf ⟨37,43⟩ ⟨52,4⟩ ⟨104,-28⟩ 5)))) (.splitY3 (.leaf ⟨37,40⟩ ⟨120,-2⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨37,40⟩ ⟨136,-4⟩ ⟨14,-6⟩ 2) (.leaf ⟨21,30⟩ ⟨98,14⟩ ⟨8,-2⟩ 3))))
private theorem c_23 : checkTwoVarTree true (671744) (638976) (16384) (16384) (425984) (819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.leaf ⟨39,43⟩ ⟨142,8⟩ ⟨0,0⟩ 4) (.leaf ⟨11,11⟩ ⟨40,-1⟩ ⟨0,0⟩ 2))
private theorem c_24 : checkTwoVarTree true (704512) (638976) (16384) (16384) (425984) (819200) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (688128) (638976) (32768) (16384) (425984) (819200) (32768) (32768) t_25 = true := combine_splitX2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨38,55⟩ ⟨120,16⟩ ⟨0,0⟩ 2) (.leaf ⟨28,71⟩ ⟨21,10⟩ ⟨140,16⟩ 3)) (.splitY3 (.leaf ⟨7,15⟩ ⟨0,0⟩ ⟨32,3⟩ 2) (.leaf ⟨28,43⟩ ⟨0,0⟩ ⟨114,-8⟩ 4)))
private theorem c_26 : checkTwoVarTree true (688128) (638976) (32768) (16384) (491520) (802816) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨19,40⟩ ⟨0,0⟩ ⟨112,0⟩ 4) (.leaf ⟨2,7⟩ ⟨0,0⟩ ⟨17,4⟩ 6)) (.splitX2 .skip (.splitX3 (.leaf ⟨14,41⟩ ⟨0,0⟩ ⟨112,16⟩ 4) (.leaf ⟨20,41⟩ ⟨0,0⟩ ⟨120,0⟩ 3)))) (.splitY3 (.leaf ⟨22,41⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 .skip (.leaf ⟨11,21⟩ ⟨0,0⟩ ⟨68,4⟩ 4))))
private theorem c_27 : checkTwoVarTree true (688128) (638976) (32768) (16384) (491520) (835584) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (688128) (638976) (32768) (16384) (491520) (819200) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_25 t_28
private theorem c_29 : checkTwoVarTree true (688128) (638976) (32768) (16384) (458752) (819200) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := .splitY2 t_22 t_29
private theorem c_30 : checkTwoVarTree true (688128) (622592) (32768) (32768) (458752) (819200) (65536) (32768) t_30 = true := combine_splitY2 (by decide) c_22 c_29
private def t_31 : TwoVarTree := (.splitX2 (.leaf ⟨45,43⟩ ⟨128,4⟩ ⟨0,0⟩ 3) (.leaf ⟨42,37⟩ ⟨102,0⟩ ⟨0,0⟩ 1))
private theorem c_31 : checkTwoVarTree true (753664) (606208) (32768) (16384) (425984) (819200) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨41,33⟩ ⟨92,-8⟩ ⟨0,0⟩ 2) (.splitX3 (.splitY3 (.leaf ⟨41,41⟩ ⟨112,2⟩ ⟨0,0⟩ 1) (.leaf ⟨41,35⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨35,56⟩ ⟨0,0⟩ ⟨136,-4⟩ 5) (.leaf ⟨73,57⟩ ⟨108,-8⟩ ⟨101,-48⟩ 4)))) (.splitY2 (.splitY3 (.leaf ⟨71,59⟩ ⟨128,0⟩ ⟨14,-6⟩ 1) (.leaf ⟨42,33⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨21,17⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree true (753664) (606208) (32768) (16384) (491520) (819200) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (753664) (606208) (32768) (16384) (458752) (819200) (65536) (32768) t_33 = true := combine_splitX3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.leaf ⟨45,43⟩ ⟨144,4⟩ ⟨0,0⟩ 2) (.leaf ⟨47,39⟩ ⟨128,0⟩ ⟨0,0⟩ 1))
private theorem c_34 : checkTwoVarTree true (753664) (638976) (32768) (16384) (425984) (819200) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨57,51⟩ ⟨130,0⟩ ⟨0,0⟩ 1) (.leaf ⟨41,39⟩ ⟨104,2⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨41,39⟩ ⟨126,0⟩ ⟨14,-6⟩ 2) (.leaf ⟨8,7⟩ ⟨24,0⟩ ⟨0,0⟩ 1)) (.splitY3 (.splitX2 (.leaf ⟨41,35⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨47,39⟩ ⟨128,-4⟩ ⟨0,0⟩ 1)) (.splitX2 (.leaf ⟨9,21⟩ ⟨0,0⟩ ⟨60,8⟩ 5) (.leaf ⟨42,37⟩ ⟨120,0⟩ ⟨14,-5⟩ 2)))))
private theorem c_35 : checkTwoVarTree true (753664) (638976) (32768) (16384) (491520) (819200) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (753664) (638976) (32768) (16384) (458752) (819200) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY2 t_33 t_36
private theorem c_37 : checkTwoVarTree true (753664) (622592) (32768) (32768) (458752) (819200) (65536) (32768) t_37 = true := combine_splitY2 (by decide) c_33 c_36
private def t_38 : TwoVarTree := .splitX2 t_30 t_37
private theorem c_38 : checkTwoVarTree true (720896) (622592) (65536) (32768) (458752) (819200) (65536) (32768) t_38 = true := combine_splitX2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := .splitY2 t_17 t_38
private theorem c_39 : checkTwoVarTree true (720896) (589824) (65536) (65536) (458752) (819200) (65536) (32768) t_39 = true := combine_splitY2 (by decide) c_17 c_38
private def t_40 : TwoVarTree := .splitX2 t_4 t_39
private theorem c_40 : checkTwoVarTree true (655360) (589824) (131072) (65536) (458752) (819200) (65536) (32768) t_40 = true := combine_splitX2 (by decide) c_4 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨17,56⟩ ⟨0,0⟩ ⟨156,16⟩ 3) (.leaf ⟨23,44⟩ ⟨38,4⟩ ⟨112,-8⟩ 2)) (.splitY2 (.splitX2 .skip (.leaf ⟨17,40⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.leaf ⟨13,41⟩ ⟨0,0⟩ ⟨148,16⟩ 3))) (.splitY3 (.splitY2 (.leaf ⟨19,41⟩ ⟨0,0⟩ ⟨124,0⟩ 3) (.leaf ⟨25,44⟩ ⟨28,4⟩ ⟨130,-8⟩ 3)) (.splitY2 .skip (.leaf ⟨14,25⟩ ⟨0,0⟩ ⟨104,-4⟩ 3))))
private theorem c_41 : checkTwoVarTree true (557056) (688128) (32768) (32768) (425984) (802816) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitY3 (.leaf ⟨28,0⟩ ⟨33,-37⟩ ⟨8,-16⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨7,20⟩ ⟨0,0⟩ ⟨58,4⟩ 4) (.leaf ⟨35,35⟩ ⟨124,-8⟩ ⟨0,0⟩ 1)) (.leaf ⟨19,30⟩ ⟨104,16⟩ ⟨0,0⟩ 2)))
private theorem c_42 : checkTwoVarTree true (622592) (688128) (32768) (32768) (409600) (802816) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨6,13⟩ ⟨0,0⟩ ⟨34,1⟩ 3) (.leaf ⟨34,43⟩ ⟨142,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leaf ⟨17,43⟩ ⟨0,0⟩ ⟨130,16⟩ 4) (.splitX2 (.leafQ3 3) (.leaf ⟨20,29⟩ ⟨104,16⟩ ⟨0,0⟩ 1))))
private theorem c_43 : checkTwoVarTree true (622592) (688128) (32768) (32768) (442368) (802816) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (622592) (688128) (32768) (32768) (425984) (802816) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitX2 t_41 t_44
private theorem c_45 : checkTwoVarTree true (589824) (688128) (65536) (32768) (425984) (802816) (32768) (16384) t_45 = true := combine_splitX2 (by decide) c_41 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨17,39⟩ ⟨138,24⟩ ⟨0,0⟩ 2) (.leaf ⟨17,24⟩ ⟨108,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨17,24⟩ ⟨120,-4⟩ ⟨0,0⟩ 2)))
private theorem c_46 : checkTwoVarTree true (557056) (753664) (32768) (32768) (409600) (802816) (16384) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨7,12⟩ ⟨4,0⟩ ⟨44,-4⟩ 3) (.leaf ⟨17,24⟩ ⟨112,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_47 : checkTwoVarTree true (557056) (753664) (32768) (32768) (442368) (802816) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitX3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (557056) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_48 = true := combine_splitX3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨19,23⟩ ⟨104,-4⟩ ⟨0,0⟩ 1) (.leaf ⟨20,25⟩ ⟨102,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨19,24⟩ ⟨112,0⟩ ⟨0,0⟩ 2))
private theorem c_49 : checkTwoVarTree true (622592) (753664) (32768) (32768) (425984) (802816) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (589824) (753664) (65536) (32768) (425984) (802816) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_45 t_50
private theorem c_51 : checkTwoVarTree true (589824) (720896) (65536) (65536) (425984) (802816) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.leaf ⟨2,6⟩ ⟨0,0⟩ ⟨26,3⟩ 4) (.leaf ⟨9,39⟩ ⟨0,0⟩ ⟨148,24⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨34,37⟩ ⟨100,-4⟩ ⟨122,-33⟩ 5)))) (.splitY3 (.splitY2 .skip (.leafQ3 4)) .skip))
private theorem c_52 : checkTwoVarTree true (557056) (688128) (32768) (32768) (425984) (835584) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨3,10⟩ ⟨0,0⟩ ⟨32,4⟩ 4) (.leaf ⟨13,41⟩ ⟨0,0⟩ ⟨132,12⟩ 3)) (.leaf ⟨35,41⟩ ⟨124,-2⟩ ⟨30,-11⟩ 1)) (.splitX2 (.leaf ⟨19,22⟩ ⟨104,-2⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨48,-2⟩ ⟨0,0⟩ 1)))
private theorem c_53 : checkTwoVarTree true (622592) (688128) (32768) (32768) (409600) (827392) (16384) (8192) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨10,41⟩ ⟨0,0⟩ ⟨128,8⟩ 5) .skip) (.leaf ⟨10,18⟩ ⟨59,14⟩ ⟨10,-1⟩ 2)) (.splitX2 (.splitX3 (.leaf ⟨9,23⟩ ⟨0,0⟩ ⟨96,2⟩ 3) (.leafQ3 6)) (.leaf ⟨20,21⟩ ⟨108,-4⟩ ⟨0,0⟩ 2)))
private theorem c_54 : checkTwoVarTree true (622592) (688128) (32768) (32768) (409600) (843776) (16384) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY3 t_53 t_54
private theorem c_55 : checkTwoVarTree true (622592) (688128) (32768) (32768) (409600) (835584) (16384) (16384) t_55 = true := combine_splitY3 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨16,41⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 (.splitX2 .skip (.leaf ⟨36,52⟩ ⟨72,8⟩ ⟨145,-22⟩ 3)) (.splitX2 (.leafQ3 4) (.leaf ⟨7,13⟩ ⟨0,0⟩ ⟨56,-2⟩ 4))))
private theorem c_56 : checkTwoVarTree true (622592) (688128) (32768) (32768) (442368) (835584) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (622592) (688128) (32768) (32768) (425984) (835584) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitX2 t_52 t_57
private theorem c_58 : checkTwoVarTree true (589824) (688128) (65536) (32768) (425984) (835584) (32768) (16384) t_58 = true := combine_splitX2 (by decide) c_52 c_57
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.leafQ3 8)))
private theorem c_59 : checkTwoVarTree true (557056) (753664) (32768) (32768) (409600) (835584) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_60 : checkTwoVarTree true (557056) (753664) (32768) (32768) (442368) (835584) (16384) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (557056) (753664) (32768) (32768) (425984) (835584) (32768) (16384) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨19,23⟩ ⟨110,0⟩ ⟨0,0⟩ 2) (.leaf ⟨19,24⟩ ⟨122,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨10,11⟩ ⟨60,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨19,23⟩ ⟨134,0⟩ ⟨0,0⟩ 2)))
private theorem c_62 : checkTwoVarTree true (622592) (753664) (32768) (32768) (409600) (835584) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.leaf ⟨19,23⟩ ⟨122,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨9,11⟩ ⟨66,0⟩ ⟨0,0⟩ 2)))
private theorem c_63 : checkTwoVarTree true (622592) (753664) (32768) (32768) (442368) (835584) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (622592) (753664) (32768) (32768) (425984) (835584) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (589824) (753664) (65536) (32768) (425984) (835584) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitY2 t_58 t_65
private theorem c_66 : checkTwoVarTree true (589824) (720896) (65536) (65536) (425984) (835584) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_58 c_65
private def t_67 : TwoVarTree := .splitY3 t_51 t_66
private theorem c_67 : checkTwoVarTree true (589824) (720896) (65536) (65536) (425984) (819200) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_51 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨15,40⟩ ⟨0,0⟩ ⟨136,16⟩ 2)) (.splitY2 .skip (.leafQ3 4))) (.splitY3 (.splitY2 .skip (.leafQ3 6)) .skip))
private theorem c_68 : checkTwoVarTree true (557056) (688128) (32768) (32768) (491520) (802816) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨13,22⟩ ⟨0,0⟩ ⟨64,-2⟩ 2) (.leaf ⟨13,22⟩ ⟨10,2⟩ ⟨62,-2⟩ 3)) (.splitY2 (.leaf ⟨26,45⟩ ⟨7,2⟩ ⟨144,0⟩ 4) (.splitX2 (.leafQ3 3) (.leafQ3 3))))
private theorem c_69 : checkTwoVarTree true (622592) (688128) (32768) (32768) (475136) (802816) (16384) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨7,11⟩ ⟨0,0⟩ ⟨34,-1⟩ 3) (.splitX2 (.leafQ3 3) (.leafQ3 4))) (.splitY2 (.leaf ⟨16,41⟩ ⟨0,0⟩ ⟨128,20⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_70 : checkTwoVarTree true (622592) (688128) (32768) (32768) (507904) (802816) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (622592) (688128) (32768) (32768) (491520) (802816) (32768) (16384) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitX2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (589824) (688128) (65536) (32768) (491520) (802816) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨15,24⟩ ⟨0,0⟩ ⟨104,-4⟩ 4) (.splitX2 (.leafQ3 3) (.leafQ3 5))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_73 : checkTwoVarTree true (557056) (753664) (32768) (32768) (475136) (802816) (16384) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 6)))
private theorem c_74 : checkTwoVarTree true (557056) (753664) (32768) (32768) (507904) (802816) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (557056) (753664) (32768) (32768) (491520) (802816) (32768) (16384) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY3 (.leaf ⟨19,23⟩ ⟨94,-2⟩ ⟨0,0⟩ 4) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨10,11⟩ ⟨50,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨19,23⟩ ⟨112,0⟩ ⟨0,0⟩ 1)))
private theorem c_76 : checkTwoVarTree true (622592) (753664) (32768) (32768) (475136) (802816) (16384) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨10,13⟩ ⟨50,2⟩ ⟨0,0⟩ 1)) (.leaf ⟨19,23⟩ ⟨104,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨19,23⟩ ⟨116,-4⟩ ⟨0,0⟩ 4)))
private theorem c_77 : checkTwoVarTree true (622592) (753664) (32768) (32768) (507904) (802816) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (622592) (753664) (32768) (32768) (491520) (802816) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (589824) (753664) (65536) (32768) (491520) (802816) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitY2 t_72 t_79
private theorem c_80 : checkTwoVarTree true (589824) (720896) (65536) (65536) (491520) (802816) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_72 c_79
private def t_81 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 .skip (.leafQ3 3))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4))))
private theorem c_81 : checkTwoVarTree true (589824) (688128) (65536) (32768) (491520) (835584) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 5)) (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_82 : checkTwoVarTree true (557056) (753664) (32768) (32768) (491520) (835584) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨19,23⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_83 : checkTwoVarTree true (622592) (753664) (32768) (32768) (475136) (835584) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_84 : checkTwoVarTree true (622592) (753664) (32768) (32768) (507904) (835584) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX3 t_83 t_84
private theorem c_85 : checkTwoVarTree true (622592) (753664) (32768) (32768) (491520) (835584) (32768) (16384) t_85 = true := combine_splitX3 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitX2 t_82 t_85
private theorem c_86 : checkTwoVarTree true (589824) (753664) (65536) (32768) (491520) (835584) (32768) (16384) t_86 = true := combine_splitX2 (by decide) c_82 c_85
private def t_87 : TwoVarTree := .splitY2 t_81 t_86
private theorem c_87 : checkTwoVarTree true (589824) (720896) (65536) (65536) (491520) (835584) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_81 c_86
private def t_88 : TwoVarTree := .splitY3 t_80 t_87
private theorem c_88 : checkTwoVarTree true (589824) (720896) (65536) (65536) (491520) (819200) (32768) (32768) t_88 = true := combine_splitY3 (by decide) c_80 c_87
private def t_89 : TwoVarTree := .splitX3 t_67 t_88
private theorem c_89 : checkTwoVarTree true (589824) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_89 = true := combine_splitX3 (by decide) c_67 c_88
private def t_90 : TwoVarTree := (.splitY2 (.leaf ⟨38,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨21,21⟩ ⟨76,0⟩ ⟨0,0⟩ 1))
private theorem c_90 : checkTwoVarTree true (688128) (688128) (32768) (32768) (425984) (802816) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨21,20⟩ ⟨88,-4⟩ ⟨0,0⟩ 2) (.leaf ⟨11,14⟩ ⟨48,5⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,23⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨38,37⟩ ⟨126,-4⟩ ⟨14,-4⟩ 3) (.leaf ⟨21,21⟩ ⟨88,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨21,20⟩ ⟨96,0⟩ ⟨0,0⟩ 2) (.leaf ⟨11,12⟩ ⟨48,2⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,23⟩ ⟨104,0⟩ ⟨0,0⟩ 3))))
private theorem c_91 : checkTwoVarTree true (688128) (688128) (32768) (32768) (425984) (835584) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (688128) (688128) (32768) (32768) (425984) (819200) (32768) (32768) t_92 = true := combine_splitY3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.leaf ⟨41,37⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.leaf ⟨23,21⟩ ⟨84,0⟩ ⟨0,0⟩ 2))
private theorem c_93 : checkTwoVarTree true (753664) (688128) (32768) (32768) (425984) (819200) (32768) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (720896) (688128) (65536) (32768) (425984) (819200) (32768) (32768) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨21,22⟩ ⟨112,0⟩ ⟨0,0⟩ 1) (.leaf ⟨11,12⟩ ⟨54,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,23⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))
private theorem c_95 : checkTwoVarTree true (720896) (753664) (65536) (32768) (425984) (819200) (32768) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (720896) (720896) (65536) (65536) (425984) (819200) (32768) (32768) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,21⟩ ⟨64,-3⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨38,37⟩ ⟨128,-4⟩ ⟨0,0⟩ 3) (.leaf ⟨21,21⟩ ⟨80,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨38,45⟩ ⟨128,8⟩ ⟨0,0⟩ 4) (.leaf ⟨21,23⟩ ⟨76,2⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨39,45⟩ ⟨144,8⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,21⟩ ⟨84,-2⟩ ⟨0,0⟩ 8))))
private theorem c_97 : checkTwoVarTree true (688128) (688128) (32768) (32768) (491520) (802816) (32768) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY2 (.leaf ⟨46,45⟩ ⟨136,4⟩ ⟨0,0⟩ 2) (.leaf ⟨23,21⟩ ⟨76,0⟩ ⟨0,0⟩ 1))
private theorem c_98 : checkTwoVarTree true (753664) (688128) (32768) (32768) (491520) (802816) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (720896) (688128) (65536) (32768) (491520) (802816) (32768) (16384) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨21,22⟩ ⟨94,0⟩ ⟨0,0⟩ 5) (.leaf ⟨21,23⟩ ⟨104,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))
private theorem c_100 : checkTwoVarTree true (720896) (753664) (65536) (32768) (491520) (802816) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (720896) (720896) (65536) (65536) (491520) (802816) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨15,41⟩ ⟨0,0⟩ ⟨124,16⟩ 3) (.leaf ⟨11,10⟩ ⟨40,-2⟩ ⟨0,0⟩ 1)) (.leaf ⟨21,21⟩ ⟨92,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨10,39⟩ ⟨0,0⟩ ⟨128,28⟩ 4) (.leaf ⟨11,10⟩ ⟨48,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_102 : checkTwoVarTree true (688128) (688128) (32768) (32768) (475136) (835584) (16384) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_103 : checkTwoVarTree true (688128) (688128) (32768) (32768) (507904) (835584) (16384) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX3 t_102 t_103
private theorem c_104 : checkTwoVarTree true (688128) (688128) (32768) (32768) (491520) (835584) (32768) (16384) t_104 = true := combine_splitX3 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨23,21⟩ ⟨76,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨23,22⟩ ⟨84,0⟩ ⟨0,0⟩ 2) (.leaf ⟨23,21⟩ ⟨92,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨41,37⟩ ⟨134,0⟩ ⟨0,0⟩ 2) (.leaf ⟨23,21⟩ ⟨84,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 5) (.leaf ⟨6,5⟩ ⟨21,0⟩ ⟨0,0⟩ 1)) (.leaf ⟨23,21⟩ ⟨96,0⟩ ⟨0,0⟩ 2))))
private theorem c_105 : checkTwoVarTree true (753664) (688128) (32768) (32768) (491520) (835584) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (720896) (688128) (65536) (32768) (491520) (835584) (32768) (16384) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,23⟩ ⟨108,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨21,22⟩ ⟨116,0⟩ ⟨0,0⟩ 2) (.leaf ⟨21,23⟩ ⟨128,0⟩ ⟨0,0⟩ 1))) (.splitY3 (.splitY2 (.leaf ⟨21,22⟩ ⟨106,0⟩ ⟨0,0⟩ 3) (.leaf ⟨21,23⟩ ⟨120,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨21,23⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_107 : checkTwoVarTree true (688128) (753664) (32768) (32768) (491520) (835584) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitY2 (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 1))
private theorem c_108 : checkTwoVarTree true (753664) (753664) (32768) (32768) (491520) (835584) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (720896) (753664) (65536) (32768) (491520) (835584) (32768) (16384) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := .splitY2 t_106 t_109
private theorem c_110 : checkTwoVarTree true (720896) (720896) (65536) (65536) (491520) (835584) (32768) (16384) t_110 = true := combine_splitY2 (by decide) c_106 c_109
private def t_111 : TwoVarTree := .splitY3 t_101 t_110
private theorem c_111 : checkTwoVarTree true (720896) (720896) (65536) (65536) (491520) (819200) (32768) (32768) t_111 = true := combine_splitY3 (by decide) c_101 c_110
private def t_112 : TwoVarTree := .splitX3 t_96 t_111
private theorem c_112 : checkTwoVarTree true (720896) (720896) (65536) (65536) (458752) (819200) (65536) (32768) t_112 = true := combine_splitX3 (by decide) c_96 c_111
private def t_113 : TwoVarTree := .splitX2 t_89 t_112
private theorem c_113 : checkTwoVarTree true (655360) (720896) (131072) (65536) (458752) (819200) (65536) (32768) t_113 = true := combine_splitX2 (by decide) c_89 c_112
private def t_114 : TwoVarTree := .splitY2 t_40 t_113
private theorem c_114 : checkTwoVarTree true (655360) (655360) (131072) (131072) (458752) (819200) (65536) (32768) t_114 = true := combine_splitY2 (by decide) c_40 c_113

def s3_tree_356 : TwoVarTree := t_114
theorem s3_cert_356 : checkTwoVarTree true (655360) (655360) (131072) (131072) (458752) (819200) (65536) (32768) s3_tree_356 = true := c_114

end DualSmale
