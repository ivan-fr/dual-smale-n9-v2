import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨37,41⟩ ⟨0,0⟩ ⟨128,4⟩ 3) (.leaf ⟨39,41⟩ ⟨0,0⟩ ⟨144,0⟩ 5)) (.splitX3 (.leaf ⟨37,41⟩ ⟨0,0⟩ ⟨112,0⟩ 3) (.splitY3 (.leaf ⟨39,39⟩ ⟨0,0⟩ ⟨112,0⟩ 2) (.leaf ⟨39,38⟩ ⟨0,0⟩ ⟨128,-4⟩ 2))))
private theorem c_0 : checkTwoVarTree true (327680) (819200) (65536) (32768) (688128) (606208) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨37,33⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨37,34⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨39,33⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leafQ3 5)))
private theorem c_1 : checkTwoVarTree true (294912) (884736) (32768) (32768) (688128) (606208) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨43,113⟩ ⟨144,-10⟩ ⟨67,27⟩ 3)) (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 8)) (.leaf ⟨37,34⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨39,41⟩ ⟨17,-8⟩ ⟨124,0⟩ 4) (.splitY2 (.leafQ3 4) (.leaf ⟨38,35⟩ ⟨28,-15⟩ ⟨128,0⟩ 3))))
private theorem c_2 : checkTwoVarTree true (360448) (884736) (32768) (32768) (688128) (606208) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (327680) (884736) (65536) (32768) (688128) (606208) (32768) (16384) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitY2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (606208) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) .skip) .skip) (.splitX3 (.splitY3 (.leaf ⟨37,35⟩ ⟨0,0⟩ ⟨128,-8⟩ 2) (.leaf ⟨37,36⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY3 (.leafQ3 8) .skip)))
private theorem c_5 : checkTwoVarTree true (327680) (819200) (65536) (32768) (688128) (638976) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨21,31⟩ ⟨0,0⟩ ⟨124,14⟩ 3) (.leafQ3 4)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_6 : checkTwoVarTree true (294912) (884736) (32768) (32768) (688128) (638976) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨37,43⟩ ⟨33,-14⟩ ⟨128,4⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.leaf ⟨21,20⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))
private theorem c_7 : checkTwoVarTree true (360448) (884736) (32768) (32768) (671744) (638976) (16384) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 2)))
private theorem c_8 : checkTwoVarTree true (360448) (884736) (32768) (32768) (704512) (638976) (16384) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (360448) (884736) (32768) (32768) (688128) (638976) (32768) (16384) t_9 = true := combine_splitX3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX2 t_6 t_9
private theorem c_10 : checkTwoVarTree true (327680) (884736) (65536) (32768) (688128) (638976) (32768) (16384) t_10 = true := combine_splitX2 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitY2 t_5 t_10
private theorem c_11 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (638976) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_5 c_10
private def t_12 : TwoVarTree := .splitY3 t_4 t_11
private theorem c_12 : checkTwoVarTree true (327680) (851968) (65536) (65536) (688128) (622592) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_4 c_11
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 5) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 4)) (.splitX3 (.splitY3 (.leaf ⟨23,26⟩ ⟨0,0⟩ ⟨96,8⟩ 3) (.leaf ⟨23,23⟩ ⟨0,0⟩ ⟨104,4⟩ 6)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))))
private theorem c_13 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (606208) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitX3 (.leafQ3 4) .skip) (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 5))))
private theorem c_14 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (638976) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitY3 t_13 t_14
private theorem c_15 : checkTwoVarTree true (327680) (851968) (65536) (65536) (753664) (622592) (32768) (32768) t_15 = true := combine_splitY3 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitX3 t_12 t_15
private theorem c_16 : checkTwoVarTree true (327680) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨43,-121⟩ ⟨0,0⟩ 6) (.leaf ⟨128,-4⟩ ⟨61,-153⟩ ⟨33,-35⟩ 7)) (.leaf ⟨31,28⟩ ⟨0,0⟩ ⟨64,0⟩ 2)) (.splitY3 (.leaf ⟨65,59⟩ ⟨29,-13⟩ ⟨128,-4⟩ 3) (.leaf ⟨39,46⟩ ⟨0,0⟩ ⟨128,16⟩ 2)))
private theorem c_17 : checkTwoVarTree true (425984) (819200) (32768) (32768) (688128) (606208) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨36,79⟩ ⟨128,8⟩ ⟨0,0⟩ 3) (.leaf ⟨37,79⟩ ⟨144,8⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.leaf ⟨47,100⟩ ⟨128,4⟩ ⟨30,10⟩ 2) (.leaf ⟨36,69⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.leaf ⟨39,56⟩ ⟨12,0⟩ ⟨112,24⟩ 3)))
private theorem c_18 : checkTwoVarTree true (491520) (819200) (32768) (32768) (688128) (606208) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (458752) (819200) (65536) (32768) (688128) (606208) (32768) (16384) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 5) (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨21,67⟩ ⟨128,8⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨11,-63⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨39,34⟩ ⟨33,-14⟩ ⟨92,-4⟩ 2) (.splitX2 (.leafQ3 3) (.leaf ⟨14,22⟩ ⟨58,-13⟩ ⟨0,0⟩ 3)))))
private theorem c_20 : checkTwoVarTree true (425984) (884736) (32768) (32768) (688128) (606208) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨33,47⟩ ⟨124,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨7,12⟩ ⟨28,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨21,42⟩ ⟨108,4⟩ ⟨0,0⟩ 4))
private theorem c_21 : checkTwoVarTree true (491520) (884736) (32768) (32768) (688128) (606208) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (458752) (884736) (65536) (32768) (688128) (606208) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (606208) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨37,47⟩ ⟨8,-2⟩ ⟨126,14⟩ 2) (.leaf ⟨37,34⟩ ⟨0,0⟩ ⟨128,-10⟩ 2)) (.splitY3 (.leaf ⟨39,35⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨11,12⟩ ⟨0,0⟩ ⟨44,0⟩ 3)))
private theorem c_24 : checkTwoVarTree true (425984) (819200) (32768) (32768) (688128) (638976) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨31,33⟩ ⟨60,-14⟩ ⟨22,0⟩ 3) (.leaf ⟨27,54⟩ ⟨120,4⟩ ⟨0,0⟩ 2)) (.leaf ⟨37,32⟩ ⟨0,0⟩ ⟨112,-8⟩ 4)) (.splitY3 (.leaf ⟨39,35⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY2 (.leaf ⟨39,39⟩ ⟨0,0⟩ ⟨128,2⟩ 2) (.leaf ⟨39,45⟩ ⟨22,-5⟩ ⟨128,8⟩ 4))))
private theorem c_25 : checkTwoVarTree true (491520) (819200) (32768) (32768) (688128) (638976) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (458752) (819200) (65536) (32768) (688128) (638976) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨37,35⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.splitX2 (.leaf ⟨10,59⟩ ⟨136,24⟩ ⟨0,0⟩ 4) (.leaf ⟨17,45⟩ ⟨128,16⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leaf ⟨9,25⟩ ⟨80,8⟩ ⟨0,0⟩ 3))))
private theorem c_27 : checkTwoVarTree true (425984) (884736) (32768) (32768) (671744) (638976) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leaf ⟨11,10⟩ ⟨0,0⟩ ⟨48,-2⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_28 : checkTwoVarTree true (425984) (884736) (32768) (32768) (704512) (638976) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX3 t_27 t_28
private theorem c_29 : checkTwoVarTree true (425984) (884736) (32768) (32768) (688128) (638976) (32768) (16384) t_29 = true := combine_splitX3 (by decide) c_27 c_28
private def t_30 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨27,48⟩ ⟨134,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨19,44⟩ ⟨112,8⟩ ⟨0,0⟩ 5) (.splitX2 (.leafQ3 3) (.leafQ3 4)))) (.splitX2 (.leaf ⟨11,21⟩ ⟨72,0⟩ ⟨0,0⟩ 4) (.leaf ⟨16,27⟩ ⟨92,0⟩ ⟨0,0⟩ 2)))
private theorem c_30 : checkTwoVarTree true (491520) (884736) (32768) (32768) (688128) (638976) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (458752) (884736) (65536) (32768) (688128) (638976) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY2 t_26 t_31
private theorem c_32 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (638976) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_26 c_31
private def t_33 : TwoVarTree := .splitY3 t_23 t_32
private theorem c_33 : checkTwoVarTree true (458752) (851968) (65536) (65536) (688128) (622592) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_23 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨41,37⟩ ⟨0,0⟩ ⟨110,0⟩ 2) (.leaf ⟨41,38⟩ ⟨0,0⟩ ⟨128,0⟩ 2)) (.splitY3 (.leaf ⟨42,37⟩ ⟨0,0⟩ ⟨124,0⟩ 3) (.leafQ3 3)))
private theorem c_34 : checkTwoVarTree true (425984) (819200) (32768) (32768) (753664) (606208) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨57,53⟩ ⟨0,0⟩ ⟨136,0⟩ 2) (.leaf ⟨41,36⟩ ⟨0,0⟩ ⟨112,0⟩ 4)) (.splitY3 (.leaf ⟨42,39⟩ ⟨0,0⟩ ⟨112,4⟩ 5) (.splitY2 (.leafQ3 3) (.leafQ3 4))))
private theorem c_35 : checkTwoVarTree true (491520) (819200) (32768) (32768) (753664) (606208) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (458752) (819200) (65536) (32768) (753664) (606208) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨41,37⟩ ⟨14,-7⟩ ⟨112,-4⟩ 2) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.leafQ3 6) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_37 : checkTwoVarTree true (425984) (884736) (32768) (32768) (737280) (606208) (16384) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 3)) (.splitY2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_38 : checkTwoVarTree true (425984) (884736) (32768) (32768) (770048) (606208) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (425984) (884736) (32768) (32768) (753664) (606208) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨73,73⟩ ⟨117,-40⟩ ⟨80,0⟩ 2) (.leaf ⟨29,77⟩ ⟨160,20⟩ ⟨15,8⟩ 4)) (.splitY2 (.leaf ⟨41,34⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leafQ3 3) (.leaf ⟨19,30⟩ ⟨84,-4⟩ ⟨0,0⟩ 2))))
private theorem c_40 : checkTwoVarTree true (491520) (884736) (32768) (32768) (737280) (606208) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨42,33⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_41 : checkTwoVarTree true (491520) (884736) (32768) (32768) (770048) (606208) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (491520) (884736) (32768) (32768) (753664) (606208) (32768) (16384) t_42 = true := combine_splitX3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX2 t_39 t_42
private theorem c_43 : checkTwoVarTree true (458752) (884736) (65536) (32768) (753664) (606208) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_39 c_42
private def t_44 : TwoVarTree := .splitY2 t_36 t_43
private theorem c_44 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (606208) (32768) (16384) t_44 = true := combine_splitY2 (by decide) c_36 c_43
private def t_45 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨23,19⟩ ⟨0,0⟩ ⟨80,-2⟩ 4) (.leafQ3 3)) .skip) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨41,41⟩ ⟨0,0⟩ ⟨128,6⟩ 2) (.leaf ⟨41,35⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.splitY2 .skip (.leafQ3 3)) (.leafQ3 4))))
private theorem c_45 : checkTwoVarTree true (458752) (819200) (65536) (32768) (753664) (638976) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.splitY2 (.leafQ3 2) (.leafQ3 3))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_46 : checkTwoVarTree true (425984) (884736) (32768) (32768) (753664) (638976) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leafQ3 2))))
private theorem c_47 : checkTwoVarTree true (491520) (884736) (32768) (32768) (737280) (638976) (16384) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 5)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_48 : checkTwoVarTree true (491520) (884736) (32768) (32768) (770048) (638976) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (491520) (884736) (32768) (32768) (753664) (638976) (32768) (16384) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (458752) (884736) (65536) (32768) (753664) (638976) (32768) (16384) t_50 = true := combine_splitX2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := .splitY2 t_45 t_50
private theorem c_51 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (638976) (32768) (16384) t_51 = true := combine_splitY2 (by decide) c_45 c_50
private def t_52 : TwoVarTree := .splitY3 t_44 t_51
private theorem c_52 : checkTwoVarTree true (458752) (851968) (65536) (65536) (753664) (622592) (32768) (32768) t_52 = true := combine_splitY3 (by decide) c_44 c_51
private def t_53 : TwoVarTree := .splitX3 t_33 t_52
private theorem c_53 : checkTwoVarTree true (458752) (851968) (65536) (65536) (720896) (622592) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_33 c_52
private def t_54 : TwoVarTree := .splitX2 t_16 t_53
private theorem c_54 : checkTwoVarTree true (393216) (851968) (131072) (65536) (720896) (622592) (65536) (32768) t_54 = true := combine_splitX2 (by decide) c_16 c_53
private def t_55 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨128,0⟩ ⟨13,-127⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨-3,88⟩ ⟨128,26⟩ ⟨0,0⟩ 3))))
private theorem c_55 : checkTwoVarTree true (294912) (950272) (32768) (32768) (671744) (606208) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_56 : checkTwoVarTree true (294912) (950272) (32768) (32768) (704512) (606208) (16384) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (294912) (950272) (32768) (32768) (688128) (606208) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨3,-128⟩ ⟨0,0⟩ 3) (.leaf ⟨16,77⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_58 : checkTwoVarTree true (360448) (950272) (32768) (32768) (671744) (606208) (16384) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.leaf ⟨96,-16⟩ ⟨7,-152⟩ ⟨72,-104⟩ 6)) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨43,47⟩ ⟨109,-56⟩ ⟨64,8⟩ 2))))
private theorem c_59 : checkTwoVarTree true (360448) (950272) (32768) (32768) (704512) (606208) (16384) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (360448) (950272) (32768) (32768) (688128) (606208) (32768) (16384) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (327680) (950272) (65536) (32768) (688128) (606208) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨-14,-127⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨9,45⟩ ⟨68,-4⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.leafQ3 4) .skip))) (.splitY2 (.splitX2 (.leaf ⟨6,63⟩ ⟨126,10⟩ ⟨0,0⟩ 5) (.leaf ⟨5,27⟩ ⟨67,5⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_62 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (688128) (606208) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (606208) (32768) (16384) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_64 : checkTwoVarTree true (294912) (950272) (32768) (32768) (688128) (638976) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨42,52⟩ ⟨132,-47⟩ ⟨54,8⟩ 3)) (.splitX2 (.leaf ⟨15,14⟩ ⟨31,-26⟩ ⟨0,0⟩ 3) (.leaf ⟨12,47⟩ ⟨124,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨12,47⟩ ⟨132,-2⟩ ⟨0,0⟩ 3))))
private theorem c_65 : checkTwoVarTree true (360448) (950272) (32768) (32768) (671744) (638976) (16384) (16384) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_66 : checkTwoVarTree true (360448) (950272) (32768) (32768) (704512) (638976) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (360448) (950272) (32768) (32768) (688128) (638976) (32768) (16384) t_67 = true := combine_splitX3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .splitX2 t_64 t_67
private theorem c_68 : checkTwoVarTree true (327680) (950272) (65536) (32768) (688128) (638976) (32768) (16384) t_68 = true := combine_splitX2 (by decide) c_64 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨8,63⟩ ⟨128,4⟩ ⟨0,0⟩ 3)) (.leafQ3 5)) .skip) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)))
private theorem c_69 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (688128) (638976) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨8,49⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨5,24⟩ ⟨64,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 2) (.leaf ⟨11,48⟩ ⟨132,-8⟩ ⟨50,27⟩ 2)))) .skip)
private theorem c_70 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (688128) (638976) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (688128) (638976) (32768) (16384) t_71 = true := combine_splitX2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := .splitY2 t_68 t_71
private theorem c_72 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (638976) (32768) (16384) t_72 = true := combine_splitY2 (by decide) c_68 c_71
private def t_73 : TwoVarTree := .splitY3 t_63 t_72
private theorem c_73 : checkTwoVarTree true (327680) (983040) (65536) (65536) (688128) (622592) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_63 c_72
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_74 : checkTwoVarTree true (294912) (950272) (32768) (32768) (753664) (606208) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 3))) (.splitY3 (.leafQ3 5) (.leafQ3 3)))
private theorem c_75 : checkTwoVarTree true (360448) (950272) (32768) (32768) (753664) (606208) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (327680) (950272) (65536) (32768) (753664) (606208) (32768) (16384) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_77 : checkTwoVarTree true (294912) (1015808) (32768) (32768) (753664) (606208) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨17,77⟩ ⟨144,-8⟩ ⟨76,51⟩ 2)) .skip) (.splitY2 (.leafQ3 7) .skip)) (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)))
private theorem c_78 : checkTwoVarTree true (360448) (1015808) (32768) (32768) (753664) (606208) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := .splitX2 t_77 t_78
private theorem c_79 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (753664) (606208) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_77 c_78
private def t_80 : TwoVarTree := .splitY2 t_76 t_79
private theorem c_80 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (606208) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_76 c_79
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 3)) (.splitY3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_81 : checkTwoVarTree true (327680) (950272) (65536) (32768) (753664) (638976) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 6)) (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.splitY2 (.leafQ3 2) .skip)) (.splitY3 (.leafQ3 3) (.leafQ3 3))))
private theorem c_82 : checkTwoVarTree true (327680) (1015808) (65536) (32768) (753664) (638976) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (638976) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (327680) (983040) (65536) (65536) (753664) (622592) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitX3 t_73 t_84
private theorem c_85 : checkTwoVarTree true (327680) (983040) (65536) (65536) (720896) (622592) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_73 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitX2 (.leaf ⟨19,74⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨15,46⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨6,23⟩ ⟨68,4⟩ ⟨0,0⟩ 3) (.leaf ⟨11,26⟩ ⟨88,4⟩ ⟨0,0⟩ 2)) (.splitY3 (.splitX2 (.leafQ3 2) (.leaf ⟨8,23⟩ ⟨72,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 2) (.leaf ⟨10,64⟩ ⟨200,48⟩ ⟨10,7⟩ 3)))))
private theorem c_86 : checkTwoVarTree true (425984) (933888) (32768) (16384) (688128) (622592) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨17,52⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨5,23⟩ ⟨68,8⟩ ⟨0,0⟩ 5)) (.leaf ⟨4,21⟩ ⟨58,4⟩ ⟨0,0⟩ 4)) (.leaf ⟨10,27⟩ ⟨94,0⟩ ⟨0,0⟩ 4))
private theorem c_87 : checkTwoVarTree true (425984) (966656) (32768) (16384) (688128) (622592) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (425984) (950272) (32768) (32768) (688128) (622592) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨5,13⟩ ⟨64,8⟩ ⟨0,0⟩ 5) (.leaf ⟨7,13⟩ ⟨176,0⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_89 : checkTwoVarTree true (491520) (950272) (32768) (32768) (688128) (622592) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (458752) (950272) (65536) (32768) (688128) (622592) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .skip
private theorem c_91 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (688128) (622592) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (458752) (983040) (65536) (65536) (688128) (622592) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leaf ⟨9,62⟩ ⟨120,26⟩ ⟨27,23⟩ 3)) (.splitX2 (.leaf ⟨16,59⟩ ⟨112,0⟩ ⟨53,29⟩ 2) (.leaf ⟨13,47⟩ ⟨116,8⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨14,47⟩ ⟨128,4⟩ ⟨0,0⟩ 3))))
private theorem c_93 : checkTwoVarTree true (425984) (950272) (32768) (32768) (737280) (606208) (16384) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_94 : checkTwoVarTree true (425984) (950272) (32768) (32768) (770048) (606208) (16384) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitX3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (425984) (950272) (32768) (32768) (753664) (606208) (32768) (16384) t_95 = true := combine_splitX3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨19,42⟩ ⟨124,4⟩ ⟨0,0⟩ 3) (.splitY3 (.leafQ3 2) (.leafQ3 2))) (.splitY2 (.leaf ⟨17,30⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip)) .skip)
private theorem c_96 : checkTwoVarTree true (491520) (950272) (32768) (32768) (753664) (606208) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (458752) (950272) (65536) (32768) (753664) (606208) (32768) (16384) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (753664) (606208) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (458752) (983040) (65536) (65536) (753664) (606208) (32768) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.splitX2 (.leafQ3 2) (.leaf ⟨22,47⟩ ⟨146,-16⟩ ⟨29,13⟩ 3))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_100 : checkTwoVarTree true (425984) (950272) (32768) (32768) (737280) (638976) (16384) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 4))
private theorem c_101 : checkTwoVarTree true (425984) (950272) (32768) (32768) (770048) (638976) (16384) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (425984) (950272) (32768) (32768) (753664) (638976) (32768) (16384) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨11,42⟩ ⟨136,32⟩ ⟨0,0⟩ 3) (.leafQ3 2)) (.leaf ⟨6,13⟩ ⟨176,16⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_103 : checkTwoVarTree true (491520) (950272) (32768) (32768) (753664) (638976) (32768) (16384) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (458752) (950272) (65536) (32768) (753664) (638976) (32768) (16384) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .skip
private theorem c_105 : checkTwoVarTree true (458752) (1015808) (65536) (32768) (753664) (638976) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (458752) (983040) (65536) (65536) (753664) (638976) (32768) (16384) t_106 = true := combine_splitY2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := .splitY3 t_99 t_106
private theorem c_107 : checkTwoVarTree true (458752) (983040) (65536) (65536) (753664) (622592) (32768) (32768) t_107 = true := combine_splitY3 (by decide) c_99 c_106
private def t_108 : TwoVarTree := .splitX3 t_92 t_107
private theorem c_108 : checkTwoVarTree true (458752) (983040) (65536) (65536) (720896) (622592) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_92 c_107
private def t_109 : TwoVarTree := .splitX2 t_85 t_108
private theorem c_109 : checkTwoVarTree true (393216) (983040) (131072) (65536) (720896) (622592) (65536) (32768) t_109 = true := combine_splitX2 (by decide) c_85 c_108
private def t_110 : TwoVarTree := .splitY2 t_54 t_109
private theorem c_110 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (622592) (65536) (32768) t_110 = true := combine_splitY2 (by decide) c_54 c_109

def s3_tree_375 : TwoVarTree := t_110
theorem s3_cert_375 : checkTwoVarTree true (393216) (917504) (131072) (131072) (720896) (622592) (65536) (32768) s3_tree_375 = true := c_110

end DualSmale
