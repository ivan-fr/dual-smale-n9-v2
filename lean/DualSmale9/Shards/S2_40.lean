import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨29,-88⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX2 (.leaf ⟨28,-87⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitX3 (.leaf ⟨15,-44⟩ ⟨0,0⟩ ⟨64,2⟩ 2) .skip))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,123⟩ 3)) (.splitY3 (.leaf ⟨96,-16⟩ ⟨0,0⟩ ⟨90,151⟩ 4) (.splitY2 (.leaf ⟨48,6⟩ ⟨0,0⟩ ⟨25,76⟩ 7) (.leaf ⟨46,-85⟩ ⟨0,0⟩ ⟨152,12⟩ 6)))) .skip)
private theorem c_0 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (688128) (-770048) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,124⟩ 8) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,124⟩ 3)) (.leaf ⟨32,-103⟩ ⟨0,0⟩ ⟨128,-2⟩ 6)) (.splitY3 (.leaf ⟨22,-30⟩ ⟨0,0⟩ ⟨60,13⟩ 4) (.leaf ⟨23,-43⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) .skip)
private theorem c_1 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (688128) (-770048) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .splitY2 t_0 t_1
private theorem c_2 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (688128) (-770048) (32768) (16384) t_2 = true := combine_splitY2 (by decide) c_0 c_1
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨47,-99⟩ ⟨0,0⟩ ⟨128,10⟩ 4) (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨28,61⟩ 3)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨46,119⟩ 4) (.leaf ⟨116,-8⟩ ⟨0,0⟩ ⟨63,135⟩ 4))) (.splitX3 (.splitY3 .skip (.leaf ⟨18,-127⟩ ⟨0,0⟩ ⟨128,-36⟩ 3)) .skip))
private theorem c_3 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (688128) (-737280) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨37,122⟩ 5) (.leaf ⟨-1,1⟩ ⟨118,-8⟩ ⟨0,0⟩ 6)) (.splitY3 (.leaf ⟨128,-20⟩ ⟨0,0⟩ ⟨69,122⟩ 3) (.leaf ⟨39,-127⟩ ⟨0,0⟩ ⟨128,-12⟩ 2))) (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨126,-8⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨45,-115⟩ ⟨0,0⟩ ⟨128,-2⟩ 3) (.leaf ⟨128,-14⟩ ⟨0,0⟩ ⟨52,105⟩ 2))))
private theorem c_4 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (671744) (-737280) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,120⟩ 3) (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨50,119⟩ 4))
private theorem c_5 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (704512) (-737280) (16384) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (688128) (-737280) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨55,122⟩ 3) (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨57,105⟩ 3)) .skip)
private theorem c_7 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (688128) (-737280) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitX2 t_6 t_7
private theorem c_8 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (688128) (-737280) (32768) (16384) t_8 = true := combine_splitX2 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_3 t_8
private theorem c_9 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (688128) (-737280) (32768) (16384) t_9 = true := combine_splitY2 (by decide) c_3 c_8
private def t_10 : TwoVarTree := .splitY3 t_2 t_9
private theorem c_10 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (688128) (-753664) (32768) (32768) t_10 = true := combine_splitY3 (by decide) c_2 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨88,2⟩ ⟨0,0⟩ ⟨81,171⟩ 4) .skip) .skip) (.splitX2 (.splitX3 (.leaf ⟨80,12⟩ ⟨0,0⟩ ⟨55,149⟩ 4) .skip) .skip)) (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨31,-64⟩ ⟨0,0⟩ ⟨128,8⟩ 3) (.leaf ⟨39,-74⟩ ⟨0,0⟩ ⟨128,8⟩ 4)) (.leaf ⟨80,-12⟩ ⟨0,0⟩ ⟨95,143⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨37,-92⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨32,2⟩ ⟨0,0⟩ ⟨23,56⟩ 3)) .skip)))
private theorem c_11 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (753664) (-753664) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX3 t_10 t_11
private theorem c_12 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (720896) (-753664) (65536) (32768) t_12 = true := combine_splitX3 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (720896) (-753664) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (720896) (-753664) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨142,-14⟩ ⟨0,0⟩ ⟨55,110⟩ 3) (.leaf ⟨25,-118⟩ ⟨0,0⟩ ⟨128,-20⟩ 7)) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨37,-118⟩ ⟨0,0⟩ ⟨128,-8⟩ 4)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨47,-118⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.leaf ⟨48,2⟩ ⟨0,0⟩ ⟨13,36⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨27,59⟩ 4))))
private theorem c_15 : checkTwoVarTree false (-1015808) (32768) (32768) (32768) (688128) (-704512) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.leaf ⟨144,2⟩ ⟨0,0⟩ ⟨41,110⟩ 3) (.leaf ⟨52,-117⟩ ⟨0,0⟩ ⟨128,0⟩ 8))
private theorem c_16 : checkTwoVarTree false (-950272) (32768) (32768) (32768) (688128) (-704512) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree false (-983040) (32768) (65536) (32768) (688128) (-704512) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-22⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,1⟩ ⟨120,-12⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitX3 (.leaf ⟨112,-20⟩ ⟨0,0⟩ ⟨48,73⟩ 3) (.leaf ⟨29,-59⟩ ⟨0,0⟩ ⟨64,4⟩ 3)) (.splitX3 (.leaf ⟨104,8⟩ ⟨0,0⟩ ⟨26,73⟩ 2) (.leaf ⟨144,-24⟩ ⟨0,0⟩ ⟨73,118⟩ 3))))
private theorem c_18 : checkTwoVarTree false (-1015808) (81920) (32768) (16384) (688128) (-704512) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨106,10⟩ ⟨0,0⟩ ⟨26,73⟩ 2) (.leaf ⟨75,-118⟩ ⟨0,0⟩ ⟨128,20⟩ 3)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨13,37⟩ 2) (.leaf ⟨128,-12⟩ ⟨0,0⟩ ⟨59,100⟩ 3))))
private theorem c_19 : checkTwoVarTree false (-1015808) (114688) (32768) (16384) (688128) (-704512) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitY2 t_18 t_19
private theorem c_20 : checkTwoVarTree false (-1015808) (98304) (32768) (32768) (688128) (-704512) (32768) (16384) t_20 = true := combine_splitY2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := (.splitX3 (.leaf ⟨64,-141⟩ ⟨0,0⟩ ⟨112,0⟩ 3) (.leaf ⟨77,-117⟩ ⟨0,0⟩ ⟨128,18⟩ 6))
private theorem c_21 : checkTwoVarTree false (-950272) (98304) (32768) (32768) (688128) (-704512) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX2 t_20 t_21
private theorem c_22 : checkTwoVarTree false (-983040) (98304) (65536) (32768) (688128) (-704512) (32768) (16384) t_22 = true := combine_splitX2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY2 t_17 t_22
private theorem c_23 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (688128) (-704512) (32768) (16384) t_23 = true := combine_splitY2 (by decide) c_17 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,73⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,73⟩ 6)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,73⟩ 6) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨108,-16⟩ ⟨0,0⟩ ⟨49,71⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_24 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (688128) (-671744) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (688128) (-688128) (32768) (32768) t_25 = true := combine_splitY3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨29,57⟩ 4) (.leaf ⟨48,6⟩ ⟨0,0⟩ ⟨35,71⟩ 6)) .skip) (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨56,115⟩ 5) (.leaf ⟨96,4⟩ ⟨0,0⟩ ⟨64,127⟩ 5)) .skip))
private theorem c_26 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (753664) (-704512) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨55,-106⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨68,109⟩ 3)) (.splitX3 (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨59,112⟩ 5) .skip)) (.splitX2 (.splitX3 (.leaf ⟨128,8⟩ ⟨0,0⟩ ⟨49,114⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨66,109⟩ 3)) (.splitX3 (.leaf ⟨30,-61⟩ ⟨0,0⟩ ⟨64,0⟩ 4) .skip)))
private theorem c_27 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (753664) (-671744) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitY3 t_26 t_27
private theorem c_28 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (753664) (-688128) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := .splitX3 t_25 t_28
private theorem c_29 : checkTwoVarTree false (-983040) (65536) (65536) (65536) (720896) (-688128) (65536) (32768) t_29 = true := combine_splitX3 (by decide) c_25 c_28
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))) .skip)
private theorem c_30 : checkTwoVarTree false (-851968) (65536) (65536) (65536) (720896) (-688128) (65536) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (720896) (-688128) (65536) (32768) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitY3 t_14 t_31
private theorem c_32 : checkTwoVarTree false (-917504) (65536) (131072) (65536) (720896) (-720896) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_14 c_31
private def t_33 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-24⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,12⟩ ⟨0,0⟩ 5)) (.leaf ⟨11,-22⟩ ⟨0,0⟩ ⟨32,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨86,-16⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,14⟩ ⟨0,0⟩ 4)) (.leaf ⟨11,-22⟩ ⟨0,0⟩ ⟨32,0⟩ 6)))
private theorem c_33 : checkTwoVarTree false (-1032192) (147456) (16384) (16384) (688128) (-770048) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,31⟩ 3) (.leaf ⟨112,16⟩ ⟨0,0⟩ ⟨18,123⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,121⟩ 4))
private theorem c_34 : checkTwoVarTree false (-999424) (147456) (16384) (16384) (688128) (-770048) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX2 t_33 t_34
private theorem c_35 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (688128) (-770048) (32768) (16384) t_35 = true := combine_splitX2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨86,-22⟩ ⟨0,-1⟩ 2) (.leaf ⟨-1,1⟩ ⟨118,-20⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,14⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨112,-26⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,1⟩ ⟨84,-20⟩ ⟨0,-1⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,-20⟩ ⟨0,0⟩ 6)))
private theorem c_36 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (688128) (-770048) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨60,28⟩ ⟨0,-1⟩ 7) (.leaf ⟨-1,1⟩ ⟨108,-28⟩ ⟨0,0⟩ 3)) (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨0,0⟩ 4)) (.splitY3 (.leaf ⟨28,-3⟩ ⟨0,0⟩ ⟨13,31⟩ 4) (.leaf ⟨128,-24⟩ ⟨0,0⟩ ⟨62,123⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,121⟩ 3))
private theorem c_37 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (688128) (-770048) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-12⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨33,-105⟩ ⟨0,0⟩ ⟨128,4⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨25,62⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨41,121⟩ 3))
private theorem c_38 : checkTwoVarTree false (-999424) (188416) (16384) (8192) (688128) (-770048) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY2 t_37 t_38
private theorem c_39 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (688128) (-770048) (32768) (16384) t_39 = true := combine_splitY2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX2 t_36 t_39
private theorem c_40 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (688128) (-770048) (32768) (16384) t_40 = true := combine_splitX2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY2 t_35 t_40
private theorem c_41 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (688128) (-770048) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨128,-12⟩ ⟨0,0⟩ ⟨59,123⟩ 5)) .skip)
private theorem c_42 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (688128) (-770048) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (688128) (-770048) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY2 (.leaf ⟨-1,1⟩ ⟨94,-2⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 7))
private theorem c_44 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (688128) (-770048) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,18⟩ ⟨0,0⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨31,124⟩ 4) (.leaf ⟨-1,1⟩ ⟨104,-24⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨29,124⟩ 4) (.leaf ⟨-1,1⟩ ⟨112,-8⟩ ⟨0,0⟩ 3)))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨40,121⟩ 3))
private theorem c_45 : checkTwoVarTree false (-999424) (204800) (16384) (8192) (688128) (-770048) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-8⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨-1,1⟩ ⟨108,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨112,-12⟩ ⟨0,0⟩ 4))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,61⟩ 3))
private theorem c_46 : checkTwoVarTree false (-999424) (221184) (16384) (8192) (688128) (-770048) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitY2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (688128) (-770048) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .splitX2 t_44 t_47
private theorem c_48 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (688128) (-770048) (32768) (16384) t_48 = true := combine_splitX2 (by decide) c_44 c_47
private def t_49 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨-1,1⟩ ⟨134,-10⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-48⟩ ⟨0,0⟩ 5)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,61⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨-1,0⟩ ⟨96,32⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨120,-32⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,122⟩ 3))))
private theorem c_49 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (688128) (-770048) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (688128) (-770048) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨8,31⟩ 5) (.leaf ⟨128,20⟩ ⟨0,0⟩ ⟨18,123⟩ 4)) .skip)
private theorem c_51 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (688128) (-770048) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (688128) (-770048) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY2 t_43 t_52
private theorem c_53 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (688128) (-770048) (32768) (16384) t_53 = true := combine_splitY2 (by decide) c_43 c_52
private def t_54 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨11,30⟩ 6)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨11,30⟩ 7))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,101⟩ 3) (.splitY3 (.leaf ⟨16,-105⟩ ⟨0,0⟩ ⟨128,-24⟩ 4) (.leaf ⟨64,-4⟩ ⟨0,0⟩ ⟨31,60⟩ 3))))
private theorem c_54 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (688128) (-737280) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨128,-24⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,1⟩ ⟨74,-32⟩ ⟨0,-1⟩ 3))
private theorem c_55 : checkTwoVarTree false (-1032192) (180224) (16384) (16384) (688128) (-737280) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.leaf ⟨128,-20⟩ ⟨0,0⟩ ⟨58,101⟩ 6) (.splitX2 (.leaf ⟨-1,1⟩ ⟨104,-16⟩ ⟨0,0⟩ 5) (.splitY3 (.leaf ⟨16,-109⟩ ⟨0,0⟩ ⟨128,-20⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨49,120⟩ 3))))
private theorem c_56 : checkTwoVarTree false (-999424) (172032) (16384) (8192) (688128) (-737280) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.leaf ⟨64,-6⟩ ⟨0,0⟩ ⟨23,51⟩ 5) (.splitX2 (.leaf ⟨-1,1⟩ ⟨108,-16⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨24,-109⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leaf ⟨-1,0⟩ ⟨68,16⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨112,-2⟩ ⟨0,0⟩ ⟨43,120⟩ 3) (.leaf ⟨-1,1⟩ ⟨104,-12⟩ ⟨0,0⟩ 3)))))
private theorem c_57 : checkTwoVarTree false (-999424) (188416) (16384) (8192) (688128) (-737280) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (-999424) (180224) (16384) (16384) (688128) (-737280) (32768) (16384) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (688128) (-737280) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitY2 t_54 t_59
private theorem c_60 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (688128) (-737280) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_54 c_59
private def t_61 : TwoVarTree := (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨32,101⟩ 6) (.splitY3 .skip (.leaf ⟨17,-61⟩ ⟨0,0⟩ ⟨64,-4⟩ 3)))
private theorem c_61 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (688128) (-737280) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (688128) (-737280) (32768) (16384) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_63 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (688128) (-737280) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.splitX2 (.leaf ⟨-1,1⟩ ⟨112,-36⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-1,0⟩ ⟨64,26⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨108,-8⟩ ⟨0,0⟩ 2)) (.leaf ⟨-1,1⟩ ⟨104,-4⟩ ⟨0,0⟩ 4)))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨30,103⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-30⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-8⟩ ⟨0,0⟩ 5))))
private theorem c_64 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (688128) (-737280) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX2 t_63 t_64
private theorem c_65 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (688128) (-737280) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨-1,1⟩ ⟨128,-56⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨112,-48⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨-1,0⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨-1,1⟩ ⟨120,-36⟩ ⟨0,0⟩ 3)))))
private theorem c_66 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (688128) (-737280) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (688128) (-737280) (32768) (16384) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,51⟩ 3) (.leaf ⟨110,-14⟩ ⟨0,0⟩ ⟨39,71⟩ 2)) (.splitY3 (.leaf ⟨8,-125⟩ ⟨0,0⟩ ⟨128,-32⟩ 5) (.leaf ⟨28,-1⟩ ⟨0,0⟩ ⟨9,24⟩ 3)))
private theorem c_68 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (688128) (-737280) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX2 t_67 t_68
private theorem c_69 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (688128) (-737280) (32768) (16384) t_69 = true := combine_splitX2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := .splitY2 t_62 t_69
private theorem c_70 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (688128) (-737280) (32768) (16384) t_70 = true := combine_splitY2 (by decide) c_62 c_69
private def t_71 : TwoVarTree := .splitY3 t_53 t_70
private theorem c_71 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (688128) (-753664) (32768) (32768) t_71 = true := combine_splitY3 (by decide) c_53 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨37,-62⟩ ⟨0,0⟩ ⟨128,8⟩ 4) .skip) .skip) (.splitX2 (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨94,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) .skip) (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨41,-85⟩ ⟨0,0⟩ ⟨152,-12⟩ 3) .skip) (.splitX3 (.leaf ⟨37,-77⟩ ⟨0,0⟩ ⟨128,16⟩ 3) .skip)))) .skip))
private theorem c_72 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (753664) (-770048) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨20,-91⟩ ⟨0,0⟩ ⟨128,-32⟩ 5) (.leaf ⟨33,-64⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX3 (.leaf ⟨22,-91⟩ ⟨0,0⟩ ⟨128,-20⟩ 5) (.leaf ⟨37,-64⟩ ⟨0,0⟩ ⟨128,8⟩ 3))) (.splitX3 (.leaf ⟨23,-91⟩ ⟨0,0⟩ ⟨128,-20⟩ 6) .skip))
private theorem c_73 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (753664) (-737280) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨31,-90⟩ ⟨0,0⟩ ⟨128,-12⟩ 5) (.leaf ⟨41,-64⟩ ⟨0,0⟩ ⟨128,16⟩ 3)) (.leaf ⟨-1,1⟩ ⟨126,-20⟩ ⟨0,0⟩ 6)) (.splitX3 (.leaf ⟨18,-45⟩ ⟨0,0⟩ ⟨64,0⟩ 6) .skip))
private theorem c_74 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (753664) (-737280) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY2 t_73 t_74
private theorem c_75 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (753664) (-737280) (32768) (16384) t_75 = true := combine_splitY2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .skip
private theorem c_76 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (753664) (-737280) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := .splitX2 t_75 t_76
private theorem c_77 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (753664) (-737280) (32768) (16384) t_77 = true := combine_splitX2 (by decide) c_75 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨52,-89⟩ ⟨0,0⟩ ⟨128,28⟩ 5) .skip) (.splitX3 (.leaf ⟨54,-89⟩ ⟨0,0⟩ ⟨128,16⟩ 4) .skip)))
private theorem c_78 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (753664) (-737280) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX3 (.leaf ⟨31,-44⟩ ⟨0,0⟩ ⟨64,12⟩ 4) (.leaf ⟨49,-60⟩ ⟨0,0⟩ ⟨112,32⟩ 2)) (.splitX3 (.leaf ⟨17,-26⟩ ⟨0,0⟩ ⟨36,7⟩ 4) (.leaf ⟨61,-78⟩ ⟨0,0⟩ ⟨144,24⟩ 2))))
private theorem c_79 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (753664) (-737280) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (753664) (-737280) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .skip
private theorem c_81 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (753664) (-737280) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (753664) (-737280) (32768) (16384) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_77 t_82
private theorem c_83 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (753664) (-737280) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_77 c_82
private def t_84 : TwoVarTree := .splitY3 t_72 t_83
private theorem c_84 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (753664) (-753664) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_72 c_83
private def t_85 : TwoVarTree := .splitX3 t_71 t_84
private theorem c_85 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (720896) (-753664) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_71 c_84
private def t_86 : TwoVarTree := .skip
private theorem c_86 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (720896) (-753664) (65536) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (720896) (-753664) (65536) (32768) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨128,-12⟩ ⟨0,0⟩ ⟨53,100⟩ 3)) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨43,101⟩ 3)) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_88 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (688128) (-688128) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitX2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,10⟩ ⟨0,0⟩ ⟨37,101⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨142,-20⟩ ⟨0,0⟩ ⟨57,102⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_89 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (688128) (-688128) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (688128) (-688128) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨122,16⟩ ⟨0,0⟩ ⟨27,74⟩ 2) (.leaf ⟨45,-148⟩ ⟨0,0⟩ ⟨128,-12⟩ 4)) (.leaf ⟨59,2⟩ ⟨0,0⟩ ⟨4,9⟩ 2))
private theorem c_91 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (688128) (-688128) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (688128) (-688128) (32768) (32768) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨55,116⟩ 4) (.leaf ⟨34,-85⟩ ⟨0,0⟩ ⟨128,-20⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,-34⟩ ⟨0,0⟩ 7) (.leaf ⟨29,-30⟩ ⟨0,0⟩ ⟨56,14⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨56,115⟩ 4) (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨89,127⟩ 4)))
private theorem c_93 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (753664) (-704512) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,1⟩ ⟨118,-28⟩ ⟨0,0⟩ 6)) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨55,115⟩ 4) (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨79,127⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨55,116⟩ 5) (.leaf ⟨29,-42⟩ ⟨0,0⟩ ⟨64,12⟩ 3))))
private theorem c_94 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (753664) (-704512) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY2 t_93 t_94
private theorem c_95 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (753664) (-704512) (32768) (16384) t_95 = true := combine_splitY2 (by decide) c_93 c_94
private def t_96 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leaf ⟨70,-107⟩ ⟨0,0⟩ ⟨128,10⟩ 3)) .skip)
private theorem c_96 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (753664) (-704512) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitX2 t_95 t_96
private theorem c_97 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (753664) (-704512) (32768) (16384) t_97 = true := combine_splitX2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨65,110⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨116,-38⟩ ⟨0,0⟩ 6))) (.splitX3 (.leaf ⟨126,-2⟩ ⟨0,0⟩ ⟨51,99⟩ 3) (.leaf ⟨19,-58⟩ ⟨0,0⟩ ⟨64,-16⟩ 4)))
private theorem c_98 : checkTwoVarTree false (-1015808) (147456) (32768) (16384) (753664) (-671744) (32768) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.splitX3 (.leaf ⟨124,12⟩ ⟨0,0⟩ ⟨35,100⟩ 3) (.leaf ⟨120,-14⟩ ⟨0,0⟩ ⟨65,110⟩ 4)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨120,-20⟩ ⟨0,0⟩ 6) (.leaf ⟨128,-4⟩ ⟨0,0⟩ ⟨69,110⟩ 4))))
private theorem c_99 : checkTwoVarTree false (-1015808) (180224) (32768) (16384) (753664) (-671744) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitY2 t_98 t_99
private theorem c_100 : checkTwoVarTree false (-1015808) (163840) (32768) (32768) (753664) (-671744) (32768) (16384) t_100 = true := combine_splitY2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX3 (.leaf ⟨32,-69⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨48,-115⟩ ⟨0,0⟩ ⟨128,-16⟩ 6))
private theorem c_101 : checkTwoVarTree false (-950272) (163840) (32768) (32768) (753664) (-671744) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (753664) (-671744) (32768) (16384) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY3 t_97 t_102
private theorem c_103 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (753664) (-688128) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_97 c_102
private def t_104 : TwoVarTree := .splitX3 t_92 t_103
private theorem c_104 : checkTwoVarTree false (-983040) (163840) (65536) (32768) (720896) (-688128) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_92 c_103
private def t_105 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 2))))
private theorem c_105 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (688128) (-688128) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_106 : checkTwoVarTree false (-1032192) (212992) (16384) (16384) (753664) (-688128) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨55,116⟩ 6) (.leaf ⟨58,-83⟩ ⟨0,0⟩ ⟨128,12⟩ 3)) (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨27,-58⟩ ⟨0,0⟩ ⟨64,0⟩ 4))) (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨27,58⟩ 8) (.leaf ⟨58,-83⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨27,-58⟩ ⟨0,0⟩ ⟨64,0⟩ 4))))
private theorem c_107 : checkTwoVarTree false (-999424) (212992) (16384) (16384) (753664) (-688128) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX2 t_106 t_107
private theorem c_108 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (753664) (-688128) (32768) (32768) t_108 = true := combine_splitX2 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX3 t_105 t_108
private theorem c_109 : checkTwoVarTree false (-1015808) (212992) (32768) (16384) (720896) (-688128) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_105 c_108
private def t_110 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_110 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (688128) (-688128) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3))
private theorem c_111 : checkTwoVarTree false (-1032192) (245760) (16384) (16384) (753664) (-688128) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨33,-59⟩ ⟨0,0⟩ ⟨64,8⟩ 5) (.leaf ⟨58,-91⟩ ⟨0,0⟩ ⟨128,16⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨35,-58⟩ ⟨0,0⟩ ⟨64,4⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,-40⟩ ⟨0,0⟩ 5) (.leaf ⟨23,-49⟩ ⟨0,0⟩ ⟨64,-8⟩ 3)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨-1,1⟩ ⟨116,-60⟩ ⟨0,0⟩ 5))))
private theorem c_112 : checkTwoVarTree false (-999424) (245760) (16384) (16384) (753664) (-688128) (32768) (32768) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := .splitX2 t_111 t_112
private theorem c_113 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (753664) (-688128) (32768) (32768) t_113 = true := combine_splitX2 (by decide) c_111 c_112
private def t_114 : TwoVarTree := .splitX3 t_110 t_113
private theorem c_114 : checkTwoVarTree false (-1015808) (245760) (32768) (16384) (720896) (-688128) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_110 c_113
private def t_115 : TwoVarTree := .splitY2 t_109 t_114
private theorem c_115 : checkTwoVarTree false (-1015808) (229376) (32768) (32768) (720896) (-688128) (65536) (32768) t_115 = true := combine_splitY2 (by decide) c_109 c_114
private def t_116 : TwoVarTree := (.splitY3 (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,16⟩ ⟨0,0⟩ ⟨26,75⟩ 2) (.leaf ⟨78,-20⟩ ⟨0,0⟩ ⟨37,51⟩ 3)) (.splitX3 (.leaf ⟨148,-2⟩ ⟨0,0⟩ ⟨43,76⟩ 2) (.leaf ⟨144,4⟩ ⟨0,0⟩ ⟨38,103⟩ 3))) (.splitX3 (.leaf ⟨21,11⟩ ⟨0,0⟩ ⟨0,14⟩ 2) (.leaf ⟨70,-131⟩ ⟨0,0⟩ ⟨112,16⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,41⟩ 3))
private theorem c_116 : checkTwoVarTree false (-950272) (212992) (32768) (16384) (688128) (-688128) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨104,-26⟩ ⟨0,0⟩ ⟨43,67⟩ 3)) (.leaf ⟨-1,1⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨112,-20⟩ ⟨0,0⟩ ⟨47,68⟩ 3)) (.leaf ⟨-1,0⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_117 : checkTwoVarTree false (-966656) (245760) (16384) (16384) (688128) (-688128) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨26,57⟩ 2) (.leaf ⟨89,-129⟩ ⟨0,0⟩ ⟨112,20⟩ 3)) (.leaf ⟨106,0⟩ ⟨0,0⟩ ⟨29,41⟩ 5))
private theorem c_118 : checkTwoVarTree false (-933888) (245760) (16384) (16384) (688128) (-688128) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree false (-950272) (245760) (32768) (16384) (688128) (-688128) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY2 t_116 t_119
private theorem c_120 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (688128) (-688128) (32768) (32768) t_120 = true := combine_splitY2 (by decide) c_116 c_119
private def t_121 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.leaf ⟨128,2⟩ ⟨0,0⟩ ⟨57,116⟩ 3) (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨38,95⟩ 3)) .skip) (.splitX3 (.leaf ⟨50,0⟩ ⟨0,0⟩ ⟨17,33⟩ 3) (.leaf ⟨136,-8⟩ ⟨0,0⟩ ⟨65,110⟩ 5)))
private theorem c_121 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (753664) (-688128) (32768) (32768) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree false (-950272) (229376) (32768) (32768) (720896) (-688128) (65536) (32768) t_122 = true := combine_splitX3 (by decide) c_120 c_121
private def t_123 : TwoVarTree := .splitX2 t_115 t_122
private theorem c_123 : checkTwoVarTree false (-983040) (229376) (65536) (32768) (720896) (-688128) (65536) (32768) t_123 = true := combine_splitX2 (by decide) c_115 c_122
private def t_124 : TwoVarTree := .splitY2 t_104 t_123
private theorem c_124 : checkTwoVarTree false (-983040) (196608) (65536) (65536) (720896) (-688128) (65536) (32768) t_124 = true := combine_splitY2 (by decide) c_104 c_123
private def t_125 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨20,45⟩ 2)) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨27,57⟩ 2) .skip) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,41⟩ 3)) .skip)) .skip)
private theorem c_125 : checkTwoVarTree false (-851968) (196608) (65536) (65536) (720896) (-688128) (65536) (32768) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitX2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (720896) (-688128) (65536) (32768) t_126 = true := combine_splitX2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY3 t_87 t_126
private theorem c_127 : checkTwoVarTree false (-917504) (196608) (131072) (65536) (720896) (-720896) (65536) (65536) t_127 = true := combine_splitY3 (by decide) c_87 c_126
private def t_128 : TwoVarTree := .splitY2 t_32 t_127
private theorem c_128 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (720896) (-720896) (65536) (65536) t_128 = true := combine_splitY2 (by decide) c_32 c_127

def s2_tree_40 : TwoVarTree := t_128
theorem s2_cert_40 : checkTwoVarTree false (-917504) (131072) (131072) (131072) (720896) (-720896) (65536) (65536) s2_tree_40 = true := c_128

end DualSmale
