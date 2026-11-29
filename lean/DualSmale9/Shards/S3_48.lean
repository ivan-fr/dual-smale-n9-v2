import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨60,-26⟩ ⟨0,0⟩ ⟨0,1⟩ 5) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) .skip)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))))
private theorem c_0 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-983040) (65536) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨58,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 6) (.leaf ⟨60,-24⟩ ⟨0,0⟩ ⟨0,1⟩ 7)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_1 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-983040) (32768) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨31,-33⟩ 6) (.leaf ⟨0,0⟩ ⟨50,0⟩ ⟨9,-10⟩ 3))) (.splitY3 (.leaf ⟨124,-4⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 5))))
private theorem c_2 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-1015808) (98304) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨-1,2⟩ 3) (.leaf ⟨48,2⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)) (.splitX3 .skip (.leaf ⟨60,-20⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_3 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-1015808) (98304) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitX2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-1015808) (98304) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := (.leaf ⟨62,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_5 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-950272) (98304) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitX3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-983040) (98304) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitY3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-983040) (65536) (65536) (65536) t_7 = true := combine_splitY3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 7) (.splitX2 .skip (.splitY3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3) (.leaf ⟨0,0⟩ ⟨67,0⟩ ⟨8,-12⟩ 2))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_8 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-983040) (32768) (65536) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨84,4⟩ ⟨16,-21⟩ 3) (.leaf ⟨0,0⟩ ⟨36,0⟩ ⟨5,-5⟩ 2))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨107,176⟩ ⟨96,0⟩ 4) (.leaf ⟨0,0⟩ ⟨27,-5⟩ ⟨4,-10⟩ 3)) (.leaf ⟨0,0⟩ ⟨102,2⟩ ⟨19,-20⟩ 3))))
private theorem c_9 : checkTwoVarTree true (-753664) (737280) (32768) (16384) (-1015808) (98304) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨68,8⟩ ⟨14,-19⟩ 4) (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨17,-23⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨120,-12⟩ ⟨17,-36⟩ 3) (.leaf ⟨0,0⟩ ⟨70,0⟩ ⟨9,-11⟩ 2))))
private theorem c_10 : checkTwoVarTree true (-753664) (770048) (32768) (16384) (-1015808) (98304) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitY2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-1015808) (98304) (32768) (32768) t_11 = true := combine_splitY2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_12 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-950272) (98304) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-983040) (98304) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitY3 t_8 t_13
private theorem c_14 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-983040) (65536) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_8 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨92,20⟩ ⟨0,0⟩ ⟨-1,1⟩ 4) (.splitX3 (.leaf ⟨56,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨64,36⟩ ⟨0,0⟩ ⟨-1,0⟩ 2))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_15 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-983040) (32768) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 7) (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 5) (.splitX2 (.leaf ⟨0,0⟩ ⟨105,171⟩ ⟨96,-2⟩ 3) (.leaf ⟨0,0⟩ ⟨47,165⟩ ⟨96,16⟩ 5))) (.leaf ⟨58,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_16 : checkTwoVarTree true (-704512) (737280) (16384) (16384) (-1015808) (98304) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨126,-8⟩ ⟨0,0⟩ ⟨-1,2⟩ 3) (.leaf ⟨44,-6⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)) (.splitX3 (.splitY2 .skip (.splitX2 (.leaf ⟨116,-8⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) .skip)) (.leaf ⟨60,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2)))
private theorem c_17 : checkTwoVarTree true (-671744) (737280) (16384) (16384) (-1015808) (98304) (32768) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitX2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-688128) (737280) (32768) (16384) (-1015808) (98304) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨120,8⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨7,-11⟩ 5)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨43,-7⟩ ⟨8,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨31,177⟩ ⟨80,32⟩ 3)) (.leaf ⟨0,0⟩ ⟨44,-1⟩ ⟨8,-16⟩ 4)) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨15,-22⟩ 4)))
private theorem c_19 : checkTwoVarTree true (-704512) (770048) (16384) (16384) (-1015808) (98304) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX3 (.leaf ⟨124,-8⟩ ⟨0,0⟩ ⟨-1,2⟩ 8) (.leaf ⟨40,-4⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2))
private theorem c_20 : checkTwoVarTree true (-671744) (770048) (16384) (16384) (-1015808) (81920) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨140,-4⟩ ⟨36,-69⟩ 5) (.leaf ⟨0,0⟩ ⟨27,51⟩ ⟨32,0⟩ 4)) (.splitY3 (.leaf ⟨118,-6⟩ ⟨0,0⟩ ⟨-1,2⟩ 5) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨35,-58⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨110,8⟩ ⟨29,-56⟩ 6) (.leaf ⟨0,0⟩ ⟨65,158⟩ ⟨96,0⟩ 4)))) (.leaf ⟨60,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2))
private theorem c_21 : checkTwoVarTree true (-671744) (770048) (16384) (16384) (-1015808) (114688) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-671744) (770048) (16384) (16384) (-1015808) (98304) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitX2 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-688128) (770048) (32768) (16384) (-1015808) (98304) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitY2 t_18 t_23
private theorem c_24 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-1015808) (98304) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_18 c_23
private def t_25 : TwoVarTree := (.leaf ⟨62,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_25 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-950272) (98304) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-983040) (98304) (65536) (32768) t_26 = true := combine_splitX3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY3 t_15 t_26
private theorem c_27 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-983040) (65536) (65536) (65536) t_27 = true := combine_splitY3 (by decide) c_15 c_26
private def t_28 : TwoVarTree := .splitX2 t_14 t_27
private theorem c_28 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-983040) (65536) (65536) (65536) t_28 = true := combine_splitX2 (by decide) c_14 c_27
private def t_29 : TwoVarTree := .splitY2 t_7 t_28
private theorem c_29 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-983040) (65536) (65536) (65536) t_29 = true := combine_splitY2 (by decide) c_7 c_28
private def t_30 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨30,44⟩ ⟨1,0⟩ ⟨-1,0⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨32,56⟩ ⟨1,0⟩ ⟨-1,0⟩ 2))))
private theorem c_30 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-983040) (65536) (65536) (65536) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.leaf ⟨96,26⟩ ⟨0,0⟩ ⟨-1,1⟩ 5) (.splitX3 (.leaf ⟨56,-30⟩ ⟨0,0⟩ ⟨0,1⟩ 4) (.leaf ⟨56,38⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2))) (.splitY3 (.leaf ⟨104,18⟩ ⟨0,0⟩ ⟨-1,1⟩ 8) .skip)) (.leaf ⟨64,0⟩ ⟨1,0⟩ ⟨-1,0⟩ 3))
private theorem c_31 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-983040) (32768) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.leaf ⟨54,-18⟩ ⟨0,0⟩ ⟨0,1⟩ 3) (.leaf ⟨124,-8⟩ ⟨0,0⟩ ⟨-1,2⟩ 4)) .skip)) .skip)) (.leaf ⟨48,-8⟩ ⟨-1,-1⟩ ⟨0,1⟩ 2)) (.splitX3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨108,2⟩ ⟨25,-57⟩ 3)) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨27,-56⟩ 3))) .skip)) .skip)) (.leaf ⟨62,-16⟩ ⟨0,0⟩ ⟨0,1⟩ 2))) .skip) (.leaf ⟨64,48⟩ ⟨0,-1⟩ ⟨-1,0⟩ 2))
private theorem c_32 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-983040) (98304) (65536) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY3 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-983040) (65536) (65536) (65536) t_33 = true := combine_splitY3 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_30 t_33
private theorem c_34 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-983040) (65536) (65536) (65536) t_34 = true := combine_splitY2 (by decide) c_30 c_33
private def t_35 : TwoVarTree := .splitX2 t_29 t_34
private theorem c_35 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-983040) (65536) (65536) (65536) t_35 = true := combine_splitX2 (by decide) c_29 c_34
private def t_36 : TwoVarTree := .splitY2 t_0 t_35
private theorem c_36 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-983040) (65536) (65536) (65536) t_36 = true := combine_splitY2 (by decide) c_0 c_35
private def t_37 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_37 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (65536) (65536) (65536) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-917504) (65536) (131072) (65536) t_38 = true := combine_splitX3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨130,123⟩ ⟨96,0⟩ 8) (.leaf ⟨0,0⟩ ⟨147,124⟩ ⟨96,-2⟩ 4))) .skip) (.splitX2 (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨147,148⟩ ⟨96,0⟩ 3) (.leaf ⟨0,0⟩ ⟨140,141⟩ ⟨80,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 4))) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 (.splitX2 (.splitX3 .skip (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨5,4⟩ ⟨3,0⟩ 4))) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨147,127⟩ ⟨80,0⟩ 5)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,3⟩ 2))))) .skip)))
private theorem c_39 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-1015808) (163840) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_40 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-950272) (163840) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-720896) (589824) (65536) (65536) (-983040) (163840) (65536) (32768) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_42 : checkTwoVarTree true (-589824) (589824) (65536) (65536) (-983040) (163840) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-983040) (163840) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 (.splitX3 .skip (.leafQ3 6)) (.splitX2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨159,146⟩ ⟨80,0⟩ 4)) .skip)) .skip)) (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨150,-4⟩ ⟨39,-23⟩ 4)) .skip)) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) .skip)
private theorem c_44 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-983040) (229376) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := .splitY3 t_43 t_44
private theorem c_45 : checkTwoVarTree true (-655360) (589824) (131072) (65536) (-983040) (196608) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_43 c_44
private def t_46 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨47,-54⟩ 4) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨37,-31⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨51,-52⟩ 4) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨38,-29⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,3⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,3⟩ 3))))
private theorem c_46 : checkTwoVarTree true (-753664) (671744) (32768) (16384) (-1015808) (163840) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨112,16⟩ ⟨33,-32⟩ 3) (.leaf ⟨0,0⟩ ⟨27,0⟩ ⟨5,-5⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨124,0⟩ ⟨35,-31⟩ 3) (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨21,-19⟩ 2)))
private theorem c_47 : checkTwoVarTree true (-770048) (704512) (16384) (16384) (-1015808) (163840) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨125,137⟩ ⟨96,0⟩ 2) .skip) (.leaf ⟨0,0⟩ ⟨68,4⟩ ⟨23,-26⟩ 4)) (.leaf ⟨120,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 2)) (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨122,127⟩ ⟨96,0⟩ 4) (.leaf ⟨0,0⟩ ⟨134,143⟩ ⟨96,4⟩ 3)) (.leaf ⟨0,0⟩ ⟨64,1⟩ ⟨16,-16⟩ 7)))
private theorem c_48 : checkTwoVarTree true (-737280) (704512) (16384) (16384) (-1015808) (163840) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX2 t_47 t_48
private theorem c_49 : checkTwoVarTree true (-753664) (704512) (32768) (16384) (-1015808) (163840) (32768) (32768) t_49 = true := combine_splitX2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitY2 t_46 t_49
private theorem c_50 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-1015808) (163840) (32768) (32768) t_50 = true := combine_splitY2 (by decide) c_46 c_49
private def t_51 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_51 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-950272) (163840) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-983040) (163840) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨153,119⟩ ⟨80,0⟩ 3) (.leaf ⟨0,0⟩ ⟨39,-6⟩ ⟨8,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨57,-8⟩ ⟨16,-12⟩ 5)) (.splitY3 (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨143,163⟩ ⟨96,4⟩ 6) (.leaf ⟨0,0⟩ ⟨112,8⟩ ⟨35,-27⟩ 4))) (.splitX3 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨142,135⟩ ⟨80,0⟩ 5) (.leaf ⟨0,0⟩ ⟨124,4⟩ ⟨37,-25⟩ 4)))))
private theorem c_53 : checkTwoVarTree true (-753664) (671744) (32768) (16384) (-1015808) (229376) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨92,4⟩ ⟨21,-17⟩ 4) (.leaf ⟨0,0⟩ ⟨80,-8⟩ ⟨11,-8⟩ 4)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨144,12⟩ ⟨55,-47⟩ 4) (.leaf ⟨0,0⟩ ⟨136,2⟩ ⟨34,-31⟩ 5)) (.splitX3 (.leaf ⟨0,0⟩ ⟨160,12⟩ ⟨58,-45⟩ 3) (.leaf ⟨0,0⟩ ⟨51,-21⟩ ⟨8,-16⟩ 4))))
private theorem c_54 : checkTwoVarTree true (-753664) (704512) (32768) (16384) (-1015808) (229376) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-1015808) (229376) (32768) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-8⟩ ⟨8,-5⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-7⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨108,-16⟩ ⟨10,-9⟩ 4) (.leaf ⟨0,0⟩ ⟨184,-16⟩ ⟨11,-8⟩ 3))))
private theorem c_56 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-950272) (229376) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitX3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-983040) (229376) (65536) (32768) t_57 = true := combine_splitX3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := .splitY3 t_52 t_57
private theorem c_58 : checkTwoVarTree true (-753664) (688128) (32768) (32768) (-983040) (196608) (65536) (65536) t_58 = true := combine_splitY3 (by decide) c_52 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨122,32⟩ ⟨0,0⟩ ⟨-2,1⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨1,3⟩ 4))) .skip) (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨124,-4⟩ ⟨0,0⟩ ⟨-1,2⟩ 2)) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨132,141⟩ ⟨96,-8⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨120,141⟩ ⟨80,-4⟩ 3) (.leaf ⟨0,0⟩ ⟨132,8⟩ ⟨42,-53⟩ 3))))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,-8⟩ ⟨0,0⟩ ⟨-1,2⟩ 2)) (.splitX3 .skip (.leaf ⟨112,8⟩ ⟨0,0⟩ ⟨-1,2⟩ 3)))))
private theorem c_59 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-1015808) (163840) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := (.leaf ⟨62,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)
private theorem c_60 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-950272) (163840) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX3 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-983040) (163840) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_59 c_60
private def t_62 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨45,51⟩ ⟨32,0⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨104,4⟩ ⟨30,-31⟩ 3) (.leaf ⟨0,0⟩ ⟨113,157⟩ ⟨96,0⟩ 3)))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨140,141⟩ ⟨80,2⟩ 2) .skip)))) .skip)) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨0,1⟩ 3))
private theorem c_62 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-983040) (229376) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-688128) (688128) (32768) (32768) (-983040) (196608) (65536) (65536) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX2 t_58 t_63
private theorem c_64 : checkTwoVarTree true (-720896) (688128) (65536) (32768) (-983040) (196608) (65536) (65536) t_64 = true := combine_splitX2 (by decide) c_58 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨112,-8⟩ ⟨18,-21⟩ 4) (.leaf ⟨0,0⟩ ⟨62,2⟩ ⟨11,-9⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨43,-8⟩ ⟨8,-16⟩ 8) (.leaf ⟨0,0⟩ ⟨108,2⟩ ⟨20,-21⟩ 3)) (.splitX3 (.leaf ⟨0,0⟩ ⟨22,-5⟩ ⟨4,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨21,-18⟩ 3))))
private theorem c_65 : checkTwoVarTree true (-753664) (737280) (32768) (16384) (-1015808) (163840) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨9,-10⟩ 3) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨9,-10⟩ 2)) (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨19,-20⟩ 5)))
private theorem c_66 : checkTwoVarTree true (-753664) (770048) (32768) (16384) (-1015808) (163840) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-1015808) (163840) (32768) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_68 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-950272) (163840) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-983040) (163840) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨168,-16⟩ ⟨11,-8⟩ 4) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨120,2⟩ ⟨31,-33⟩ 3) (.leaf ⟨0,0⟩ ⟨110,2⟩ ⟨21,-17⟩ 3)) (.leaf ⟨0,0⟩ ⟨92,-2⟩ ⟨19,-18⟩ 5))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨21,-18⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨13,-8⟩ 4)))
private theorem c_70 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-983040) (229376) (65536) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-753664) (753664) (32768) (32768) (-983040) (196608) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨97,144⟩ ⟨96,-4⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨148,-2⟩ ⟨36,-59⟩ 3) (.leaf ⟨0,0⟩ ⟨105,147⟩ ⟨96,-8⟩ 4))) (.leaf ⟨120,6⟩ ⟨0,0⟩ ⟨-1,2⟩ 2)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨30,33⟩ ⟨24,-2⟩ 3) .skip) (.leaf ⟨0,0⟩ ⟨126,149⟩ ⟨96,-6⟩ 5)) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨26,-35⟩ 6) (.leaf ⟨0,0⟩ ⟨142,2⟩ ⟨32,-33⟩ 3))))
private theorem c_72 : checkTwoVarTree true (-704512) (737280) (16384) (16384) (-1015808) (163840) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨126,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 2)) (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3)))
private theorem c_73 : checkTwoVarTree true (-671744) (737280) (16384) (16384) (-1015808) (163840) (32768) (32768) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := .splitX2 t_72 t_73
private theorem c_74 : checkTwoVarTree true (-688128) (737280) (32768) (16384) (-1015808) (163840) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_72 c_73
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨63,89⟩ ⟨48,0⟩ 5) (.leaf ⟨0,0⟩ ⟨112,12⟩ ⟨27,-35⟩ 3)) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨16,-21⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨112,4⟩ ⟨30,-35⟩ 8) (.leaf ⟨0,0⟩ ⟨96,2⟩ ⟨17,-20⟩ 4)))
private theorem c_75 : checkTwoVarTree true (-704512) (770048) (16384) (16384) (-1015808) (163840) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨101,149⟩ ⟨96,0⟩ 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨13,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨89,152⟩ ⟨96,-8⟩ 5))) (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3))
private theorem c_76 : checkTwoVarTree true (-671744) (770048) (16384) (16384) (-1015808) (147456) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨126,8⟩ ⟨44,-51⟩ 3) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨54,85⟩ ⟨48,2⟩ 2) (.leaf ⟨0,0⟩ ⟨108,141⟩ ⟨96,-8⟩ 3))) (.splitY2 (.leaf ⟨112,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.leaf ⟨0,0⟩ ⟨64,4⟩ ⟨13,-18⟩ 4)))
private theorem c_77 : checkTwoVarTree true (-671744) (770048) (16384) (16384) (-1015808) (180224) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-671744) (770048) (16384) (16384) (-1015808) (163840) (32768) (32768) t_78 = true := combine_splitY3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-688128) (770048) (32768) (16384) (-1015808) (163840) (32768) (32768) t_79 = true := combine_splitX2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := .splitY2 t_74 t_79
private theorem c_80 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-1015808) (163840) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_74 c_79
private def t_81 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-10⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨68,-6⟩ ⟨7,-11⟩ 5) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨17,-22⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨9,-10⟩ 6))))
private theorem c_81 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-950272) (163840) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-983040) (163840) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨144,2⟩ ⟨43,-55⟩ 3)) (.splitY2 (.leaf ⟨0,0⟩ ⟨112,6⟩ ⟨28,-33⟩ 5) (.leaf ⟨0,0⟩ ⟨144,4⟩ ⟨34,-31⟩ 3))) (.splitX3 (.leaf ⟨0,0⟩ ⟨122,149⟩ ⟨96,2⟩ 5) (.splitY2 (.leaf ⟨0,0⟩ ⟨146,151⟩ ⟨80,0⟩ 4) (.leaf ⟨0,0⟩ ⟨72,-8⟩ ⟨15,-17⟩ 3))))
private theorem c_83 : checkTwoVarTree true (-704512) (737280) (16384) (16384) (-1015808) (229376) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,2⟩ ⟨39,-54⟩ 4) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,153⟩ ⟨80,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨107,163⟩ ⟨96,0⟩ 3) (.leaf ⟨0,0⟩ ⟨116,161⟩ ⟨96,0⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 (.leaf ⟨0,0⟩ ⟨32,37⟩ ⟨20,1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨36,-55⟩ 5)))))
private theorem c_84 : checkTwoVarTree true (-671744) (737280) (16384) (16384) (-1015808) (229376) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-688128) (737280) (32768) (16384) (-1015808) (229376) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨59,1⟩ ⟨16,-16⟩ 4) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨18,-19⟩ 4)) (.splitX3 (.leaf ⟨0,0⟩ ⟨135,158⟩ ⟨80,0⟩ 3) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨19,-18⟩ 3)))
private theorem c_86 : checkTwoVarTree true (-704512) (770048) (16384) (16384) (-1015808) (229376) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨72,175⟩ ⟨96,16⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨60,2⟩ ⟨15,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨126,-16⟩ ⟨27,-47⟩ 4)) (.leaf ⟨0,0⟩ ⟨128,10⟩ ⟨28,-35⟩ 4))) (.splitX3 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨16,-17⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,-2⟩ ⟨32,-35⟩ 3) (.leaf ⟨0,0⟩ ⟨124,-20⟩ ⟨29,-46⟩ 3)) (.leaf ⟨0,0⟩ ⟨49,-12⟩ ⟨8,-16⟩ 4))))
private theorem c_87 : checkTwoVarTree true (-671744) (770048) (16384) (16384) (-1015808) (229376) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-688128) (770048) (32768) (16384) (-1015808) (229376) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-1015808) (229376) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨142,4⟩ ⟨21,-19⟩ 3) (.leaf ⟨0,0⟩ ⟨74,4⟩ ⟨11,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨80,4⟩ ⟨10,-9⟩ 4)) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_90 : checkTwoVarTree true (-688128) (737280) (32768) (16384) (-950272) (229376) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨11,-9⟩ 4) (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨140,0⟩ ⟨18,-21⟩ 4) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨19,-20⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨44,0⟩ ⟨5,-5⟩ 3) (.leaf ⟨0,0⟩ ⟨86,0⟩ ⟨10,-9⟩ 3))))
private theorem c_91 : checkTwoVarTree true (-688128) (770048) (32768) (16384) (-950272) (229376) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-950272) (229376) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX3 t_89 t_92
private theorem c_93 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-983040) (229376) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .splitY3 t_82 t_93
private theorem c_94 : checkTwoVarTree true (-688128) (753664) (32768) (32768) (-983040) (196608) (65536) (65536) t_94 = true := combine_splitY3 (by decide) c_82 c_93
private def t_95 : TwoVarTree := .splitX2 t_71 t_94
private theorem c_95 : checkTwoVarTree true (-720896) (753664) (65536) (32768) (-983040) (196608) (65536) (65536) t_95 = true := combine_splitX2 (by decide) c_71 c_94
private def t_96 : TwoVarTree := .splitY2 t_64 t_95
private theorem c_96 : checkTwoVarTree true (-720896) (720896) (65536) (65536) (-983040) (196608) (65536) (65536) t_96 = true := combine_splitY2 (by decide) c_64 c_95
private def t_97 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨128,16⟩ ⟨0,0⟩ ⟨-1,2⟩ 3)) (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 3)) .skip) (.splitX2 (.splitX3 .skip (.splitY2 (.leaf ⟨116,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 4) (.leaf ⟨112,12⟩ ⟨0,0⟩ ⟨-1,2⟩ 6))) (.splitX3 .skip (.leaf ⟨118,0⟩ ⟨0,0⟩ ⟨-1,2⟩ 7))))) .skip)) (.leaf ⟨50,-56⟩ ⟨-1,0⟩ ⟨1,1⟩ 4))
private theorem c_97 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-983040) (163840) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-1015808) (229376) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .skip
private theorem c_99 : checkTwoVarTree true (-622592) (737280) (32768) (16384) (-1015808) (229376) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨52,77⟩ ⟨48,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨63,74⟩ ⟨48,-6⟩ 4)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨126,-16⟩ ⟨24,-49⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,12⟩ ⟨33,-55⟩ 5) (.leaf ⟨0,0⟩ ⟨99,167⟩ ⟨96,0⟩ 5)))))
private theorem c_100 : checkTwoVarTree true (-638976) (770048) (16384) (16384) (-1015808) (212992) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨65,71⟩ ⟨48,-6⟩ 4) .skip) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨105,147⟩ ⟨80,0⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨104,161⟩ ⟨96,0⟩ 5) (.leaf ⟨0,0⟩ ⟨126,4⟩ ⟨39,-51⟩ 4)))))
private theorem c_101 : checkTwoVarTree true (-638976) (770048) (16384) (16384) (-1015808) (245760) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitY3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-638976) (770048) (16384) (16384) (-1015808) (229376) (32768) (32768) t_102 = true := combine_splitY3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨15,-29⟩ 3)) .skip) .skip))) .skip)
private theorem c_103 : checkTwoVarTree true (-606208) (770048) (16384) (16384) (-1015808) (229376) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitX2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (-622592) (770048) (32768) (16384) (-1015808) (229376) (32768) (32768) t_104 = true := combine_splitX2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := .splitY2 t_99 t_104
private theorem c_105 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-1015808) (229376) (32768) (32768) t_105 = true := combine_splitY2 (by decide) c_99 c_104
private def t_106 : TwoVarTree := .skip
private theorem c_106 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (-1015808) (229376) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-1015808) (229376) (32768) (32768) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitY2 t_98 t_107
private theorem c_108 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-1015808) (229376) (32768) (32768) t_108 = true := combine_splitY2 (by decide) c_98 c_107
private def t_109 : TwoVarTree := (.leaf ⟨64,-2⟩ ⟨0,0⟩ ⟨0,1⟩ 4)
private theorem c_109 : checkTwoVarTree true (-589824) (688128) (65536) (32768) (-950272) (229376) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY2 (.leaf ⟨64,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 4) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨62,0⟩ ⟨-1,0⟩ ⟨0,0⟩ 1)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨27,-5⟩ ⟨4,-8⟩ 2) (.leaf ⟨0,0⟩ ⟨23,-4⟩ ⟨4,-8⟩ 3)) (.leaf ⟨0,0⟩ ⟨28,-3⟩ ⟨4,-7⟩ 4)) (.leaf ⟨0,0⟩ ⟨78,0⟩ ⟨10,-9⟩ 3))) (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 4)))
private theorem c_110 : checkTwoVarTree true (-622592) (753664) (32768) (32768) (-950272) (229376) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY3 (.leaf ⟨42,-48⟩ ⟨-1,0⟩ ⟨1,1⟩ 3) (.splitY2 (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 4) (.leaf ⟨62,-2⟩ ⟨-1,0⟩ ⟨0,1⟩ 7)))
private theorem c_111 : checkTwoVarTree true (-557056) (753664) (32768) (32768) (-950272) (229376) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-589824) (753664) (65536) (32768) (-950272) (229376) (32768) (32768) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitY2 t_109 t_112
private theorem c_113 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-950272) (229376) (32768) (32768) t_113 = true := combine_splitY2 (by decide) c_109 c_112
private def t_114 : TwoVarTree := .splitX3 t_108 t_113
private theorem c_114 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-983040) (229376) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_108 c_113
private def t_115 : TwoVarTree := .splitY3 t_97 t_114
private theorem c_115 : checkTwoVarTree true (-589824) (720896) (65536) (65536) (-983040) (196608) (65536) (65536) t_115 = true := combine_splitY3 (by decide) c_97 c_114
private def t_116 : TwoVarTree := .splitX2 t_96 t_115
private theorem c_116 : checkTwoVarTree true (-655360) (720896) (131072) (65536) (-983040) (196608) (65536) (65536) t_116 = true := combine_splitX2 (by decide) c_96 c_115
private def t_117 : TwoVarTree := .splitY2 t_45 t_116
private theorem c_117 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-983040) (196608) (65536) (65536) t_117 = true := combine_splitY2 (by decide) c_45 c_116
private def t_118 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_118 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-851968) (196608) (65536) (65536) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX3 t_117 t_118
private theorem c_119 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-917504) (196608) (131072) (65536) t_119 = true := combine_splitX3 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY3 t_38 t_119
private theorem c_120 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-917504) (131072) (131072) (131072) t_120 = true := combine_splitY3 (by decide) c_38 c_119
private def t_121 : TwoVarTree := .skip
private theorem c_121 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-655360) (131072) (131072) (131072) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitX3 t_120 t_121
private theorem c_122 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-786432) (131072) (262144) (131072) t_122 = true := combine_splitX3 (by decide) c_120 c_121

def s3_tree_48 : TwoVarTree := t_122
theorem s3_cert_48 : checkTwoVarTree true (-655360) (655360) (131072) (131072) (-786432) (131072) (262144) (131072) s3_tree_48 = true := c_122

end DualSmale
