import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨96,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 5) (.leaf ⟨108,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨64,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨56,-22⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨40,-4⟩ ⟨0,1⟩ ⟨-1,-1⟩ 2)))) (.leaf ⟨46,-8⟩ ⟨0,1⟩ ⟨-1,-1⟩ 2))) (.splitX3 .skip (.leaf ⟨118,26⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)))
private theorem c_0 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-622592) (802816) (32768) (16384) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨112,-16⟩ ⟨-1,2⟩ ⟨-1,-1⟩ 3)
private theorem c_1 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-638976) (794624) (16384) (8192) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨19,-58⟩ ⟨128,-20⟩ 3) (.leaf ⟨0,0⟩ ⟨21,-52⟩ ⟨132,0⟩ 3)) (.leaf ⟨0,0⟩ ⟨22,-51⟩ ⟨124,-4⟩ 4)) (.leaf ⟨126,40⟩ ⟨-2,1⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨60,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_2 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (-638976) (811008) (16384) (8192) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨20,-49⟩ ⟨120,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨22,-49⟩ ⟨124,-6⟩ 3)) (.leaf ⟨0,0⟩ ⟨19,-49⟩ ⟨104,-2⟩ 4)) (.splitX3 .skip (.leaf ⟨106,6⟩ ⟨-1,2⟩ ⟨0,-1⟩ 3)))
private theorem c_3 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-638976) (811008) (16384) (8192) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-638976) (811008) (16384) (8192) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-638976) (802816) (16384) (16384) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := (.leaf ⟨60,-18⟩ ⟨0,1⟩ ⟨0,0⟩ 3)
private theorem c_6 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-606208) (802816) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX3 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-622592) (802816) (32768) (16384) t_7 = true := combine_splitX3 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX3 .skip (.leaf ⟨96,36⟩ ⟨-1,1⟩ ⟨0,0⟩ 3))
private theorem c_8 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-622592) (802816) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-622592) (802816) (32768) (16384) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitY2 t_0 t_9
private theorem c_10 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-622592) (802816) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨92,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 5) .skip) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨9,-19⟩ ⟨54,2⟩ 4) (.splitY2 (.leaf ⟨88,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨32,-53⟩ ⟨140,20⟩ 7))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨7,-20⟩ ⟨56,0⟩ 4))) .skip))
private theorem c_11 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-638976) (835584) (16384) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY2 (.leaf ⟨96,30⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨60,-18⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨96,16⟩ ⟨-1,1⟩ ⟨0,0⟩ 4)))
private theorem c_12 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-606208) (827392) (16384) (8192) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨92,16⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨11,-55⟩ ⟨128,2⟩ 5) (.leaf ⟨0,0⟩ ⟨12,-55⟩ ⟨128,10⟩ 5)) (.splitY2 (.leaf ⟨88,20⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨7,-31⟩ ⟨64,0⟩ 3) (.leaf ⟨0,0⟩ ⟨9,-55⟩ ⟨128,2⟩ 6)))) .skip))
private theorem c_13 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-606208) (843776) (16384) (8192) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY3 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-606208) (835584) (16384) (16384) t_14 = true := combine_splitY3 (by decide) c_12 c_13
private def t_15 : TwoVarTree := .splitX3 t_11 t_14
private theorem c_15 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-622592) (835584) (32768) (16384) t_15 = true := combine_splitX3 (by decide) c_11 c_14
private def t_16 : TwoVarTree := .skip
private theorem c_16 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (-622592) (835584) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-622592) (835584) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨10,-19⟩ ⟨56,0⟩ 3) (.splitY2 (.leaf ⟨0,0⟩ ⟨17,-53⟩ ⟨124,-2⟩ 4) (.leaf ⟨0,0⟩ ⟨18,-53⟩ ⟨128,-16⟩ 4))) (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨17,-40⟩ ⟨112,12⟩ 3))) .skip) (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨22,-37⟩ ⟨112,10⟩ 3) (.leaf ⟨0,0⟩ ⟨5,-13⟩ ⟨32,-2⟩ 5)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨20,-39⟩ ⟨128,0⟩ 5) .skip)))
private theorem c_18 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-638976) (835584) (16384) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨56,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 5) (.leaf ⟨60,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨3,-20⟩ ⟨40,-8⟩ 5) (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 3)) (.leaf ⟨88,2⟩ ⟨-1,2⟩ ⟨-1,-2⟩ 4)))
private theorem c_19 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-606208) (827392) (16384) (8192) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨13,-55⟩ ⟨128,14⟩ 4) (.leaf ⟨0,0⟩ ⟨7,-19⟩ ⟨48,0⟩ 4)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨8,-31⟩ ⟨64,0⟩ 3) (.leaf ⟨0,0⟩ ⟨10,-55⟩ ⟨128,6⟩ 5)) (.leaf ⟨0,0⟩ ⟨-3,-63⟩ ⟨128,-44⟩ 7))) .skip)
private theorem c_20 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (-606208) (843776) (16384) (8192) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨8,-19⟩ ⟨48,4⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨5,-62⟩ ⟨128,-32⟩ 4) (.leaf ⟨0,0⟩ ⟨7,-62⟩ ⟨130,-20⟩ 4))) (.splitX3 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨7,-20⟩ ⟨64,0⟩ 5) .skip)))
private theorem c_21 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-606208) (843776) (16384) (8192) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-606208) (843776) (16384) (8192) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := .splitY3 t_19 t_22
private theorem c_23 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-606208) (835584) (16384) (16384) t_23 = true := combine_splitY3 (by decide) c_19 c_22
private def t_24 : TwoVarTree := .splitX3 t_18 t_23
private theorem c_24 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-622592) (835584) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_18 c_23
private def t_25 : TwoVarTree := .skip
private theorem c_25 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-622592) (835584) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-622592) (835584) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_17 t_26
private theorem c_27 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-622592) (835584) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_17 c_26
private def t_28 : TwoVarTree := .splitY3 t_10 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-622592) (819200) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_10 c_27
private def t_29 : TwoVarTree := (.splitX2 (.leaf ⟨104,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 5) (.splitY2 (.leaf ⟨124,24⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨110,20⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨116,36⟩ ⟨-1,1⟩ ⟨0,0⟩ 4))))
private theorem c_29 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-557056) (819200) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.leaf ⟨71,6⟩ ⟨0,1⟩ ⟨-1,0⟩ 3) (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨100,20⟩ ⟨-1,1⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨88,2⟩ ⟨-1,2⟩ ⟨-1,-2⟩ 4) (.leaf ⟨64,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 2))) (.splitX3 (.splitY3 (.leaf ⟨104,28⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨110,24⟩ ⟨-1,1⟩ ⟨0,0⟩ 3))))
private theorem c_30 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-557056) (819200) (32768) (32768) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitY2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-557056) (819200) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := .splitX3 t_28 t_31
private theorem c_32 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-589824) (819200) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_28 c_31
private def t_33 : TwoVarTree := .skip
private theorem c_33 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-589824) (819200) (65536) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX2 t_32 t_33
private theorem c_34 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-589824) (819200) (65536) (32768) t_34 = true := combine_splitX2 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 6) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨41,-59⟩ ⟨144,8⟩ 3) (.leaf ⟨0,0⟩ ⟨48,-6⟩ ⟨53,73⟩ 3)) (.leafQ3 4)))
private theorem c_35 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-638976) (794624) (16384) (8192) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨13,-32⟩ ⟨80,-10⟩ 4) (.leaf ⟨0,0⟩ ⟨20,2⟩ ⟨16,39⟩ 4)) (.leafQ3 5)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨95,157⟩ 3) (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨49,89⟩ 3)) (.leafQ3 3)))
private theorem c_36 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-638976) (811008) (16384) (8192) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-638976) (802816) (16384) (16384) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.leaf ⟨126,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 5))
private theorem c_38 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-606208) (802816) (16384) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-622592) (802816) (32768) (16384) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := (.splitX3 .skip (.splitY3 (.leaf ⟨124,-20⟩ ⟨1,2⟩ ⟨-2,0⟩ 2) (.splitY2 (.leafQ3 5) (.leafQ3 3))))
private theorem c_40 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-622592) (802816) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-622592) (802816) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨30,-57⟩ ⟨120,-8⟩ 4) (.leafQ3 2)) (.leafQ3 6)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨16,-28⟩ ⟨68,1⟩ 7) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_42 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-638976) (802816) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨91,124⟩ 4) (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨93,140⟩ 6)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨27,-49⟩ ⟨128,-6⟩ 3) (.leaf ⟨0,0⟩ ⟨21,-33⟩ ⟨78,4⟩ 3)) (.leafQ3 5))) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,-6⟩ ⟨97,117⟩ 3) (.leaf ⟨0,0⟩ ⟨96,10⟩ ⟨67,150⟩ 3)) (.leafQ3 5)))
private theorem c_43 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-606208) (802816) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-622592) (802816) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 (.leafQ3 2) (.leafQ3 5))
private theorem c_45 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-622592) (802816) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-622592) (802816) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_41 t_46
private theorem c_47 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-622592) (802816) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨25,-36⟩ ⟨118,2⟩ 3) (.leaf ⟨0,0⟩ ⟨22,-51⟩ ⟨128,-4⟩ 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨23,-38⟩ ⟨128,6⟩ 3) .skip)) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨72,8⟩ ⟨74,161⟩ 5) (.leaf ⟨0,0⟩ ⟨25,-37⟩ ⟨126,8⟩ 3)) (.leafQ3 3)))
private theorem c_48 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-638976) (835584) (16384) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨20,1⟩ ⟨14,39⟩ 4) (.leaf ⟨0,0⟩ ⟨30,-59⟩ ⟨128,2⟩ 4)) (.splitX3 (.leafQ3 4) (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨24,-57⟩ ⟨128,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨32,-57⟩ ⟨124,8⟩ 3)) (.splitX3 (.leafQ3 2) (.leafQ3 4))))
private theorem c_49 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-606208) (827392) (16384) (8192) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨18,-53⟩ ⟨134,-12⟩ 3) (.leaf ⟨0,0⟩ ⟨10,-61⟩ ⟨128,-4⟩ 5)) (.splitX3 .skip (.leafQ3 4))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨21,-52⟩ ⟨132,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨80,-4⟩ ⟨82,151⟩ 4)) (.leafQ3 4)))
private theorem c_50 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-606208) (843776) (16384) (8192) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-606208) (835584) (16384) (16384) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX3 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-622592) (835584) (32768) (16384) t_52 = true := combine_splitX3 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-622592) (835584) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitX2 t_52 t_53
private theorem c_54 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-622592) (835584) (32768) (16384) t_54 = true := combine_splitX2 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 6) (.leafQ3 2)) (.leafQ3 4))
private theorem c_55 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-638976) (835584) (16384) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨32,4⟩ ⟨24,61⟩ 3) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨87,157⟩ 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨41,-53⟩ ⟨128,18⟩ 4) (.leafQ3 2)))
private theorem c_56 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-606208) (827392) (16384) (8192) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,18⟩ ⟨46,175⟩ 7) (.leafQ3 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨80,-4⟩ ⟨91,151⟩ 4) (.leafQ3 2)))
private theorem c_57 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-606208) (843776) (16384) (8192) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-606208) (835584) (16384) (16384) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-622592) (835584) (32768) (16384) t_59 = true := combine_splitX3 (by decide) c_55 c_58
private def t_60 : TwoVarTree := (.splitX3 .skip (.leafQ3 3))
private theorem c_60 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-622592) (835584) (32768) (16384) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := .splitX2 t_59 t_60
private theorem c_61 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-622592) (835584) (32768) (16384) t_61 = true := combine_splitX2 (by decide) c_59 c_60
private def t_62 : TwoVarTree := .splitY2 t_54 t_61
private theorem c_62 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-622592) (835584) (32768) (16384) t_62 = true := combine_splitY2 (by decide) c_54 c_61
private def t_63 : TwoVarTree := .splitY3 t_47 t_62
private theorem c_63 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-622592) (819200) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_47 c_62
private def t_64 : TwoVarTree := (.splitY2 (.leaf ⟨62,-16⟩ ⟨0,1⟩ ⟨-1,0⟩ 4) (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨-3,0⟩ ⟨0,0⟩ 3) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨-3,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨39,-68⟩ ⟨136,-8⟩ 4) (.leaf ⟨0,0⟩ ⟨96,4⟩ ⟨84,167⟩ 7)))) (.leaf ⟨62,2⟩ ⟨-1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨56,-44⟩ ⟨1,1⟩ ⟨-2,0⟩ 3)))
private theorem c_64 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-557056) (802816) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.leaf ⟨126,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4)
private theorem c_65 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-573440) (827392) (16384) (8192) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨21,-62⟩ ⟨128,14⟩ 4) (.leaf ⟨0,0⟩ ⟨8,-31⟩ ⟨60,-4⟩ 4)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨14,-39⟩ ⟨112,8⟩ 3) (.leaf ⟨1,0⟩ ⟨15,-14⟩ ⟨140,32⟩ 4)) (.leaf ⟨56,-18⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_66 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-573440) (843776) (16384) (8192) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨80,6⟩ ⟨51,153⟩ 3) (.leaf ⟨0,0⟩ ⟨29,-61⟩ ⟨128,8⟩ 3)) (.splitX3 (.leafQ3 4) (.leaf ⟨122,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 5)))
private theorem c_67 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-573440) (843776) (16384) (8192) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-573440) (843776) (16384) (8192) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_65 t_68
private theorem c_69 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-573440) (835584) (16384) (16384) t_69 = true := combine_splitY3 (by decide) c_65 c_68
private def t_70 : TwoVarTree := (.leaf ⟨126,40⟩ ⟨-2,1⟩ ⟨0,0⟩ 4)
private theorem c_70 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-540672) (835584) (16384) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitX3 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-557056) (835584) (32768) (16384) t_71 = true := combine_splitX3 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨114,-42⟩ ⟨1,2⟩ ⟨-4,0⟩ 3) .skip) (.splitY2 (.leaf ⟨92,-30⟩ ⟨1,2⟩ ⟨-3,-2⟩ 4) (.leaf ⟨114,-46⟩ ⟨1,2⟩ ⟨-4,0⟩ 3)))
private theorem c_72 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-557056) (835584) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-557056) (835584) (32768) (16384) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨96,-6⟩ ⟨85,143⟩ 2) (.leaf ⟨0,0⟩ ⟨36,-71⟩ ⟨128,4⟩ 2)) (.splitX3 (.leaf ⟨0,0⟩ ⟨80,6⟩ ⟨62,143⟩ 3) (.leaf ⟨0,0⟩ ⟨17,-59⟩ ⟨112,-16⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨18,-22⟩ ⟨63,19⟩ 3) (.leaf ⟨0,0⟩ ⟨7,-61⟩ ⟨128,-36⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨19,-28⟩ ⟨164,26⟩ 5) (.leaf ⟨1,0⟩ ⟨25,-19⟩ ⟨164,44⟩ 4))))
private theorem c_74 : checkTwoVarTree true (-1015808) (212992) (32768) (16384) (-573440) (835584) (16384) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,8⟩ ⟨63,139⟩ 4) (.leaf ⟨0,0⟩ ⟨31,-57⟩ ⟨118,4⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨38,-43⟩ ⟨130,34⟩ 2) (.leaf ⟨0,0⟩ ⟨80,-4⟩ ⟨85,152⟩ 3)) (.leafQ3 4)))
private theorem c_75 : checkTwoVarTree true (-1015808) (245760) (32768) (16384) (-573440) (835584) (16384) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-573440) (835584) (16384) (16384) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.leaf ⟨118,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨39,-84⟩ ⟨128,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨33,-73⟩ ⟨128,-6⟩ 5)) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨16,2⟩ ⟨10,31⟩ 3) (.leaf ⟨0,0⟩ ⟨88,6⟩ ⟨64,151⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨22,-21⟩ ⟨140,16⟩ 8) (.leaf ⟨0,0⟩ ⟨48,4⟩ ⟨45,94⟩ 3)))))
private theorem c_77 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-540672) (835584) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-557056) (835584) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨60,-4⟩ ⟨1,1⟩ ⟨-2,0⟩ 3) (.splitY2 (.splitX2 (.leafQ3 5) .skip) (.leafQ3 4))))
private theorem c_79 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-557056) (835584) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-557056) (835584) (32768) (16384) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := .splitY2 t_73 t_80
private theorem c_81 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-557056) (835584) (32768) (16384) t_81 = true := combine_splitY2 (by decide) c_73 c_80
private def t_82 : TwoVarTree := .splitY3 t_64 t_81
private theorem c_82 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-557056) (819200) (32768) (32768) t_82 = true := combine_splitY3 (by decide) c_64 c_81
private def t_83 : TwoVarTree := .splitX3 t_63 t_82
private theorem c_83 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-589824) (819200) (65536) (32768) t_83 = true := combine_splitX3 (by decide) c_63 c_82
private def t_84 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.splitX3 .skip (.leafQ3 3)) .skip)) .skip))
private theorem c_84 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-589824) (819200) (65536) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-589824) (819200) (65536) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := .splitY2 t_34 t_85
private theorem c_86 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-589824) (819200) (65536) (32768) t_86 = true := combine_splitY2 (by decide) c_34 c_85
private def t_87 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,-1⟩ ⟨1,-7⟩ ⟨208,-80⟩ 4) (.splitY3 (.leaf ⟨92,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 5) (.leaf ⟨1,-1⟩ ⟨5,-12⟩ ⟨212,-64⟩ 3))) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,-1⟩ ⟨4,-15⟩ ⟨218,-90⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨22,-41⟩ ⟨120,24⟩ 6) (.leaf ⟨0,0⟩ ⟨23,-41⟩ ⟨118,30⟩ 4))) .skip)) .skip)) .skip)
private theorem c_87 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-622592) (868352) (32768) (16384) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨7,-6⟩ ⟨144,44⟩ 4) (.leaf ⟨0,0⟩ ⟨13,-41⟩ ⟨112,0⟩ 7)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨17,-10⟩ ⟨184,64⟩ 3) (.leaf ⟨0,0⟩ ⟨6,-20⟩ ⟨54,-1⟩ 4)) .skip)) .skip)) .skip)
private theorem c_88 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-622592) (868352) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-622592) (868352) (32768) (16384) t_89 = true := combine_splitY2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-622592) (901120) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-622592) (884736) (32768) (32768) t_91 = true := combine_splitY3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨96,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨-5,-33⟩ ⟨64,-24⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨15,-54⟩ ⟨132,8⟩ 3) .skip))) (.leaf ⟨96,26⟩ ⟨-1,1⟩ ⟨0,0⟩ 3)) .skip)
private theorem c_92 : checkTwoVarTree true (-1015808) (16384) (32768) (16384) (-573440) (860160) (16384) (8192) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨-4,-33⟩ ⟨64,-16⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨8,-19⟩ ⟨54,2⟩ 4) .skip)) (.splitX2 (.leaf ⟨0,0⟩ ⟨3,-33⟩ ⟨68,-4⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨17,-38⟩ ⟨104,12⟩ 3) (.leaf ⟨0,0⟩ ⟨17,-38⟩ ⟨112,8⟩ 3)))) (.leaf ⟨92,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨96,26⟩ ⟨-1,1⟩ ⟨0,0⟩ 4)))
private theorem c_93 : checkTwoVarTree true (-1015808) (49152) (32768) (16384) (-573440) (860160) (16384) (8192) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-573440) (860160) (16384) (8192) t_94 = true := combine_splitY2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,-1⟩ ⟨3,-12⟩ ⟨218,-66⟩ 3) (.leaf ⟨1,-1⟩ ⟨2,-6⟩ ⟨210,-48⟩ 5)) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,-1⟩ ⟨5,-15⟩ ⟨204,-72⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-14⟩ ⟨136,32⟩ 3)) (.leaf ⟨1,-1⟩ ⟨1,-15⟩ ⟨204,-64⟩ 4)) .skip))
private theorem c_95 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-573440) (876544) (16384) (8192) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY3 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-573440) (868352) (16384) (16384) t_96 = true := combine_splitY3 (by decide) c_94 c_95
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨56,-20⟩ ⟨0,1⟩ ⟨-1,0⟩ 3) (.splitX2 (.splitY3 (.leaf ⟨0,-1⟩ ⟨13,-49⟩ ⟨218,-38⟩ 4) (.leaf ⟨94,10⟩ ⟨-1,1⟩ ⟨0,0⟩ 7)) (.leaf ⟨96,26⟩ ⟨-1,1⟩ ⟨0,0⟩ 6))) (.splitY3 (.leaf ⟨112,12⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨0,-1⟩ ⟨9,-28⟩ ⟨218,-42⟩ 4) (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨5,-26⟩ ⟨218,-90⟩ 3)))))
private theorem c_97 : checkTwoVarTree true (-1015808) (16384) (32768) (16384) (-540672) (868352) (16384) (16384) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨96,16⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.splitX3 (.splitY3 (.leaf ⟨94,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 4) (.leaf ⟨1,-1⟩ ⟨4,-12⟩ ⟨212,-56⟩ 3)) (.leaf ⟨96,8⟩ ⟨-1,1⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨104,16⟩ ⟨-1,1⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨8,-32⟩ ⟨218,-54⟩ 4)))
private theorem c_98 : checkTwoVarTree true (-1015808) (49152) (32768) (16384) (-540672) (868352) (16384) (16384) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-540672) (868352) (16384) (16384) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := .splitX3 t_96 t_99
private theorem c_100 : checkTwoVarTree true (-1015808) (32768) (32768) (32768) (-557056) (868352) (32768) (16384) t_100 = true := combine_splitX3 (by decide) c_96 c_99
private def t_101 : TwoVarTree := .skip
private theorem c_101 : checkTwoVarTree true (-950272) (32768) (32768) (32768) (-557056) (868352) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX2 t_100 t_101
private theorem c_102 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-557056) (868352) (32768) (16384) t_102 = true := combine_splitX2 (by decide) c_100 c_101
private def t_103 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨9,-65⟩ ⟨144,-28⟩ 4) (.leaf ⟨0,0⟩ ⟨18,-37⟩ ⟨104,14⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-65⟩ ⟨144,-24⟩ 4) (.leaf ⟨0,0⟩ ⟨23,-42⟩ ⟨124,18⟩ 5))) (.splitY2 (.leaf ⟨60,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.leaf ⟨56,-20⟩ ⟨0,1⟩ ⟨0,0⟩ 5)))
private theorem c_103 : checkTwoVarTree true (-1032192) (81920) (16384) (16384) (-573440) (860160) (16384) (8192) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨6,-5⟩ ⟨132,40⟩ 4) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨7,-19⟩ ⟨48,0⟩ 4) (.leaf ⟨0,0⟩ ⟨14,-39⟩ ⟨110,2⟩ 4)) (.leaf ⟨0,0⟩ ⟨15,-54⟩ ⟨138,-10⟩ 7)))
private theorem c_104 : checkTwoVarTree true (-1032192) (81920) (16384) (16384) (-573440) (876544) (16384) (8192) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := .splitY3 t_103 t_104
private theorem c_105 : checkTwoVarTree true (-1032192) (81920) (16384) (16384) (-573440) (868352) (16384) (16384) t_105 = true := combine_splitY3 (by decide) c_103 c_104
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY3 (.leaf ⟨60,-14⟩ ⟨0,1⟩ ⟨-1,0⟩ 3) .skip)) .skip)
private theorem c_106 : checkTwoVarTree true (-999424) (81920) (16384) (16384) (-573440) (868352) (16384) (16384) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitX2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (-573440) (868352) (16384) (16384) t_107 = true := combine_splitX2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨13,-49⟩ ⟨110,-8⟩ 3) (.leaf ⟨0,0⟩ ⟨2,-4⟩ ⟨11,2⟩ 4)) (.leaf ⟨0,0⟩ ⟨15,-49⟩ ⟨120,0⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨13,-59⟩ ⟨120,-16⟩ 3) (.leaf ⟨0,0⟩ ⟨17,-53⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨13,-51⟩ ⟨112,-8⟩ 5))) (.splitX3 .skip (.splitY3 (.leaf ⟨60,-14⟩ ⟨0,1⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_108 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-573440) (860160) (16384) (8192) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-8⟩ ⟨144,40⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨8,-27⟩ ⟨72,-8⟩ 7) (.leaf ⟨0,0⟩ ⟨17,-54⟩ ⟨136,4⟩ 4))) .skip)
private theorem c_109 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-573440) (876544) (16384) (8192) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-573440) (868352) (16384) (16384) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := .splitY2 t_107 t_110
private theorem c_111 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-573440) (868352) (16384) (16384) t_111 = true := combine_splitY2 (by decide) c_107 c_110
private def t_112 : TwoVarTree := (.splitY2 (.leaf ⟨64,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 4) (.splitX2 (.splitX3 (.leaf ⟨88,-2⟩ ⟨-1,2⟩ ⟨-1,-2⟩ 3) (.leaf ⟨60,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 3)) (.leaf ⟨62,-14⟩ ⟨0,1⟩ ⟨0,0⟩ 4)))
private theorem c_112 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-540672) (860160) (16384) (8192) t_112 = true := by decide +kernel
private def t_113 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨9,-31⟩ ⟨66,6⟩ 4) (.leaf ⟨0,0⟩ ⟨11,-54⟩ ⟨128,10⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨28,-61⟩ ⟨140,14⟩ 4) (.leaf ⟨0,0⟩ ⟨6,-19⟩ ⟨48,0⟩ 6))) (.leaf ⟨60,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.splitY3 (.leaf ⟨60,-16⟩ ⟨0,1⟩ ⟨-1,0⟩ 3) .skip)))
private theorem c_113 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (-540672) (876544) (16384) (8192) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨22,-61⟩ ⟨128,24⟩ 3) (.leaf ⟨0,0⟩ ⟨7,-19⟩ ⟨48,4⟩ 4)) (.leaf ⟨0,0⟩ ⟨-4,-31⟩ ⟨64,-24⟩ 8)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨25,-61⟩ ⟨128,8⟩ 3) (.leaf ⟨0,0⟩ ⟨2,-63⟩ ⟨136,-28⟩ 4)) (.leaf ⟨0,0⟩ ⟨18,-61⟩ ⟨128,6⟩ 5)))
private theorem c_114 : checkTwoVarTree true (-1032192) (114688) (16384) (16384) (-540672) (876544) (16384) (8192) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨9,-6⟩ ⟨130,44⟩ 7) (.splitY3 (.leaf ⟨62,-16⟩ ⟨0,1⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨11,-11⟩ ⟨146,46⟩ 3)))
private theorem c_115 : checkTwoVarTree true (-999424) (114688) (16384) (16384) (-540672) (876544) (16384) (8192) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-540672) (876544) (16384) (8192) t_116 = true := combine_splitX2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitY2 t_113 t_116
private theorem c_117 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-540672) (876544) (16384) (8192) t_117 = true := combine_splitY2 (by decide) c_113 c_116
private def t_118 : TwoVarTree := .splitY3 t_112 t_117
private theorem c_118 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-540672) (868352) (16384) (16384) t_118 = true := combine_splitY3 (by decide) c_112 c_117
private def t_119 : TwoVarTree := .splitX3 t_111 t_118
private theorem c_119 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-557056) (868352) (32768) (16384) t_119 = true := combine_splitX3 (by decide) c_111 c_118
private def t_120 : TwoVarTree := .skip
private theorem c_120 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-557056) (868352) (32768) (16384) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX2 t_119 t_120
private theorem c_121 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-557056) (868352) (32768) (16384) t_121 = true := combine_splitX2 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitY2 t_102 t_121
private theorem c_122 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-557056) (868352) (32768) (16384) t_122 = true := combine_splitY2 (by decide) c_102 c_121
private def t_123 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨6,-7⟩ ⟨148,54⟩ 3)) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨11,-11⟩ ⟨178,66⟩ 4) .skip)) .skip) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,-1⟩ ⟨2,-5⟩ ⟨218,-58⟩ 3) (.leaf ⟨1,-1⟩ ⟨9,-17⟩ ⟨218,-18⟩ 3)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,-1⟩ ⟨4,-12⟩ ⟨218,-74⟩ 3) (.leaf ⟨1,-1⟩ ⟨4,-12⟩ ⟨218,-66⟩ 6)) .skip)) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨3,-4⟩ ⟨160,56⟩ 6) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨7,-8⟩ ⟨164,56⟩ 3)) .skip)))) .skip)
private theorem c_123 : checkTwoVarTree true (-983040) (32768) (65536) (32768) (-557056) (901120) (32768) (16384) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨7,-7⟩ ⟨140,34⟩ 3)) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨7,-6⟩ ⟨144,32⟩ 3)) .skip)) .skip)
private theorem c_124 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-573440) (901120) (16384) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,-1⟩ ⟨2,-13⟩ ⟨218,-76⟩ 3) (.leaf ⟨0,0⟩ ⟨15,-55⟩ ⟨142,0⟩ 3)) (.leaf ⟨1,0⟩ ⟨7,-7⟩ ⟨152,48⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨-17,-64⟩ ⟨136,-48⟩ 4) (.leaf ⟨1,-1⟩ ⟨4,-13⟩ ⟨218,-74⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨-15,-64⟩ ⟨136,-48⟩ 4) (.leaf ⟨0,0⟩ ⟨2,-10⟩ ⟨26,1⟩ 5)))) .skip)
private theorem c_125 : checkTwoVarTree true (-1015808) (81920) (32768) (16384) (-540672) (892928) (16384) (8192) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨13,-40⟩ ⟨112,0⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨-1,-64⟩ ⟨136,-34⟩ 3) (.leaf ⟨0,0⟩ ⟨9,-55⟩ ⟨140,-4⟩ 4)) (.leaf ⟨0,0⟩ ⟨10,-55⟩ ⟨128,0⟩ 6))) .skip)
private theorem c_126 : checkTwoVarTree true (-1015808) (114688) (32768) (16384) (-540672) (892928) (16384) (8192) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-540672) (892928) (16384) (8192) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨9,-8⟩ ⟨184,60⟩ 4) .skip) (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨9,-10⟩ ⟨168,34⟩ 3)) .skip))
private theorem c_128 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-540672) (909312) (16384) (8192) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY3 t_127 t_128
private theorem c_129 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-540672) (901120) (16384) (16384) t_129 = true := combine_splitY3 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitX3 t_124 t_129
private theorem c_130 : checkTwoVarTree true (-1015808) (98304) (32768) (32768) (-557056) (901120) (32768) (16384) t_130 = true := combine_splitX3 (by decide) c_124 c_129
private def t_131 : TwoVarTree := .skip
private theorem c_131 : checkTwoVarTree true (-950272) (98304) (32768) (32768) (-557056) (901120) (32768) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := .splitX2 t_130 t_131
private theorem c_132 : checkTwoVarTree true (-983040) (98304) (65536) (32768) (-557056) (901120) (32768) (16384) t_132 = true := combine_splitX2 (by decide) c_130 c_131
private def t_133 : TwoVarTree := .splitY2 t_123 t_132
private theorem c_133 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-557056) (901120) (32768) (16384) t_133 = true := combine_splitY2 (by decide) c_123 c_132
private def t_134 : TwoVarTree := .splitY3 t_122 t_133
private theorem c_134 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-557056) (884736) (32768) (32768) t_134 = true := combine_splitY3 (by decide) c_122 c_133
private def t_135 : TwoVarTree := .splitX3 t_91 t_134
private theorem c_135 : checkTwoVarTree true (-983040) (65536) (65536) (65536) (-589824) (884736) (65536) (32768) t_135 = true := combine_splitX3 (by decide) c_91 c_134
private def t_136 : TwoVarTree := .skip
private theorem c_136 : checkTwoVarTree true (-851968) (65536) (65536) (65536) (-589824) (884736) (65536) (32768) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitX2 t_135 t_136
private theorem c_137 : checkTwoVarTree true (-917504) (65536) (131072) (65536) (-589824) (884736) (65536) (32768) t_137 = true := combine_splitX2 (by decide) c_135 c_136
private def t_138 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨21,-17⟩ ⟨168,36⟩ 3) (.leaf ⟨1,0⟩ ⟨23,-19⟩ ⟨164,44⟩ 4)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨19,-39⟩ ⟨116,8⟩ 4) .skip)) .skip)) .skip) (.splitX2 (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨29,-24⟩ ⟨192,32⟩ 5) (.leaf ⟨0,0⟩ ⟨6,-11⟩ ⟨48,2⟩ 4)) (.leafQ3 5)) .skip)) .skip)) .skip)
private theorem c_138 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-622592) (884736) (32768) (32768) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨15,-55⟩ ⟨136,-10⟩ 4) (.leaf ⟨0,0⟩ ⟨16,-55⟩ ⟨136,-8⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨14,-67⟩ ⟨148,-22⟩ 4) (.leaf ⟨0,0⟩ ⟨15,-65⟩ ⟨144,-20⟩ 4))) (.splitX3 (.leafQ3 5) (.splitY3 (.leaf ⟨1,0⟩ ⟨14,-8⟩ ⟨138,42⟩ 3) (.leaf ⟨1,0⟩ ⟨7,-4⟩ ⟨134,38⟩ 3))))
private theorem c_139 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-573440) (860160) (16384) (8192) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨7,-19⟩ ⟨48,0⟩ 4) (.leaf ⟨0,0⟩ ⟨9,-32⟩ ⟨72,-14⟩ 5)) (.splitX3 (.leafQ3 3) (.leafQ3 5)))
private theorem c_140 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-573440) (860160) (16384) (8192) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitY2 t_139 t_140
private theorem c_141 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-573440) (860160) (16384) (8192) t_141 = true := combine_splitY2 (by decide) c_139 c_140
private def t_142 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨19,-12⟩ ⟨162,44⟩ 3) (.leaf ⟨1,0⟩ ⟨21,-14⟩ ⟨148,48⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨16,-17⟩ ⟨134,6⟩ 6) (.leaf ⟨0,0⟩ ⟨21,-56⟩ ⟨146,-12⟩ 4)) (.leafQ3 5)))
private theorem c_142 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-573440) (876544) (16384) (8192) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitY3 t_141 t_142
private theorem c_143 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-573440) (868352) (16384) (16384) t_143 = true := combine_splitY3 (by decide) c_141 c_142
private def t_144 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨28,-67⟩ ⟨144,8⟩ 4) (.leaf ⟨0,0⟩ ⟨15,-25⟩ ⟨54,14⟩ 3)) (.leaf ⟨84,-2⟩ ⟨-1,2⟩ ⟨-1,-2⟩ 2)) (.splitX3 (.leaf ⟨88,2⟩ ⟨-1,2⟩ ⟨-1,-2⟩ 3) (.leaf ⟨60,-12⟩ ⟨0,1⟩ ⟨0,0⟩ 3)))
private theorem c_144 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-540672) (860160) (16384) (8192) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨20,3⟩ ⟨11,39⟩ 4) (.leaf ⟨0,0⟩ ⟨28,-57⟩ ⟨112,16⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨19,-10⟩ ⟨146,50⟩ 4) (.leaf ⟨128,0⟩ ⟨-1,2⟩ ⟨0,0⟩ 4)))
private theorem c_145 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-540672) (860160) (16384) (8192) t_145 = true := by decide +kernel
private def t_146 : TwoVarTree := .splitY2 t_144 t_145
private theorem c_146 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-540672) (860160) (16384) (8192) t_146 = true := combine_splitY2 (by decide) c_144 c_145
private def t_147 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨13,-38⟩ ⟨84,0⟩ 3) (.leaf ⟨0,0⟩ ⟨16,-53⟩ ⟨132,4⟩ 3)) (.leaf ⟨0,0⟩ ⟨3,-15⟩ ⟨33,-1⟩ 4)) (.splitY2 (.leaf ⟨0,0⟩ ⟨21,-69⟩ ⟨148,2⟩ 4) (.leaf ⟨0,0⟩ ⟨7,-61⟩ ⟨120,-4⟩ 4))) (.splitX3 (.leaf ⟨1,0⟩ ⟨11,-17⟩ ⟨140,32⟩ 7) (.splitY3 (.leaf ⟨1,0⟩ ⟨7,-6⟩ ⟨104,16⟩ 4) (.leaf ⟨1,0⟩ ⟨7,-6⟩ ⟨136,36⟩ 3))))
private theorem c_147 : checkTwoVarTree true (-1015808) (147456) (32768) (16384) (-540672) (876544) (16384) (8192) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨0,0⟩ ⟨15,-30⟩ ⟨76,2⟩ 4) (.leaf ⟨0,0⟩ ⟨19,-59⟩ ⟨136,-20⟩ 4)) (.leaf ⟨0,0⟩ ⟨80,4⟩ ⟨53,156⟩ 5)) (.splitX3 (.leaf ⟨1,0⟩ ⟨21,-11⟩ ⟨168,64⟩ 4) (.splitY3 (.leaf ⟨0,0⟩ ⟨17,-38⟩ ⟨112,6⟩ 3) (.leaf ⟨1,0⟩ ⟨12,-20⟩ ⟨146,22⟩ 3))))
private theorem c_148 : checkTwoVarTree true (-1015808) (180224) (32768) (16384) (-540672) (876544) (16384) (8192) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitY2 t_147 t_148
private theorem c_149 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-540672) (876544) (16384) (8192) t_149 = true := combine_splitY2 (by decide) c_147 c_148
private def t_150 : TwoVarTree := .splitY3 t_146 t_149
private theorem c_150 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-540672) (868352) (16384) (16384) t_150 = true := combine_splitY3 (by decide) c_146 c_149
private def t_151 : TwoVarTree := .splitX3 t_143 t_150
private theorem c_151 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-557056) (868352) (32768) (16384) t_151 = true := combine_splitX3 (by decide) c_143 c_150
private def t_152 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 (.leafQ3 5) .skip)) .skip))
private theorem c_152 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-557056) (868352) (32768) (16384) t_152 = true := by decide +kernel
private def t_153 : TwoVarTree := .splitX2 t_151 t_152
private theorem c_153 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-557056) (868352) (32768) (16384) t_153 = true := combine_splitX2 (by decide) c_151 c_152
private def t_154 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨32,6⟩ ⟨17,71⟩ 3) (.leaf ⟨0,0⟩ ⟨23,-66⟩ ⟨146,-16⟩ 3)) (.leafQ3 4)) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨80,-10⟩ ⟨91,154⟩ 3) (.leaf ⟨0,0⟩ ⟨27,-61⟩ ⟨138,-2⟩ 3)) (.leafQ3 3)))
private theorem c_154 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-573440) (860160) (16384) (8192) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨18,-20⟩ ⟨144,2⟩ 4) (.leaf ⟨1,0⟩ ⟨25,-22⟩ ⟨160,32⟩ 3)) (.leafQ3 3)) (.splitX2 (.leaf ⟨1,0⟩ ⟨34,-26⟩ ⟨202,40⟩ 4) (.leafQ3 2)))
private theorem c_155 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-573440) (876544) (16384) (8192) t_155 = true := by decide +kernel
private def t_156 : TwoVarTree := .splitY3 t_154 t_155
private theorem c_156 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-573440) (868352) (16384) (16384) t_156 = true := combine_splitY3 (by decide) c_154 c_155
private def t_157 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨18,-37⟩ ⟨80,-3⟩ 3) (.leaf ⟨0,0⟩ ⟨96,-4⟩ ⟨83,150⟩ 3)) (.splitX3 (.leafQ3 7) (.leaf ⟨0,0⟩ ⟨5,-13⟩ ⟨34,-2⟩ 5))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨48,-4⟩ ⟨49,78⟩ 3) (.leaf ⟨0,0⟩ ⟨25,-71⟩ ⟨128,-14⟩ 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨1,0⟩ ⟨20,-17⟩ ⟨134,18⟩ 4))))
private theorem c_157 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-540672) (860160) (16384) (8192) t_157 = true := by decide +kernel
private def t_158 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨17,-35⟩ ⟨86,0⟩ 4) (.leaf ⟨0,0⟩ ⟨80,6⟩ ⟨56,149⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨16,-14⟩ ⟨136,18⟩ 6) (.splitY3 (.leaf ⟨1,0⟩ ⟨14,-13⟩ ⟨118,10⟩ 3) (.leaf ⟨1,0⟩ ⟨14,-19⟩ ⟨142,16⟩ 3))))
private theorem c_158 : checkTwoVarTree true (-1015808) (212992) (32768) (16384) (-540672) (876544) (16384) (8192) t_158 = true := by decide +kernel
private def t_159 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨80,2⟩ ⟨73,157⟩ 3) (.leaf ⟨0,0⟩ ⟨80,16⟩ ⟨29,154⟩ 3)) (.splitX3 (.leaf ⟨1,0⟩ ⟨18,-17⟩ ⟨142,12⟩ 4) (.leaf ⟨1,0⟩ ⟨18,-20⟩ ⟨144,16⟩ 4)))
private theorem c_159 : checkTwoVarTree true (-1015808) (245760) (32768) (16384) (-540672) (876544) (16384) (8192) t_159 = true := by decide +kernel
private def t_160 : TwoVarTree := .splitY2 t_158 t_159
private theorem c_160 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-540672) (876544) (16384) (8192) t_160 = true := combine_splitY2 (by decide) c_158 c_159
private def t_161 : TwoVarTree := .splitY3 t_157 t_160
private theorem c_161 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-540672) (868352) (16384) (16384) t_161 = true := combine_splitY3 (by decide) c_157 c_160
private def t_162 : TwoVarTree := .splitX3 t_156 t_161
private theorem c_162 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-557056) (868352) (32768) (16384) t_162 = true := combine_splitX3 (by decide) c_156 c_161
private def t_163 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_163 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-557056) (868352) (32768) (16384) t_163 = true := by decide +kernel
private def t_164 : TwoVarTree := .splitX2 t_162 t_163
private theorem c_164 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-557056) (868352) (32768) (16384) t_164 = true := combine_splitX2 (by decide) c_162 c_163
private def t_165 : TwoVarTree := .splitY2 t_153 t_164
private theorem c_165 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-557056) (868352) (32768) (16384) t_165 = true := combine_splitY2 (by decide) c_153 c_164
private def t_166 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨10,-10⟩ ⟨148,18⟩ 8) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨7,-13⟩ ⟨44,4⟩ 3) .skip)) .skip)
private theorem c_166 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-573440) (901120) (16384) (16384) t_166 = true := by decide +kernel
private def t_167 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨15,-39⟩ ⟨112,0⟩ 4) (.leaf ⟨1,0⟩ ⟨8,-5⟩ ⟨138,48⟩ 6)) (.splitX3 .skip (.splitY3 (.leaf ⟨1,0⟩ ⟨12,-7⟩ ⟨158,48⟩ 3) .skip))) (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨16,-17⟩ ⟨144,22⟩ 3) (.leaf ⟨0,0⟩ ⟨30,-53⟩ ⟨142,18⟩ 6)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨10,-23⟩ ⟨160,16⟩ 5)))) (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨6,-11⟩ ⟨150,16⟩ 3)) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨15,-41⟩ ⟨128,10⟩ 5) .skip)))
private theorem c_167 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-540672) (901120) (16384) (16384) t_167 = true := by decide +kernel
private def t_168 : TwoVarTree := .splitX3 t_166 t_167
private theorem c_168 : checkTwoVarTree true (-1015808) (163840) (32768) (32768) (-557056) (901120) (32768) (16384) t_168 = true := combine_splitX3 (by decide) c_166 c_167
private def t_169 : TwoVarTree := .skip
private theorem c_169 : checkTwoVarTree true (-950272) (163840) (32768) (32768) (-557056) (901120) (32768) (16384) t_169 = true := by decide +kernel
private def t_170 : TwoVarTree := .splitX2 t_168 t_169
private theorem c_170 : checkTwoVarTree true (-983040) (163840) (65536) (32768) (-557056) (901120) (32768) (16384) t_170 = true := combine_splitX2 (by decide) c_168 c_169
private def t_171 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨23,-42⟩ ⟨148,-2⟩ 3) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨24,-24⟩ ⟨192,4⟩ 3) (.leaf ⟨1,0⟩ ⟨14,-17⟩ ⟨172,-16⟩ 3))) .skip)
private theorem c_171 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-573440) (901120) (16384) (16384) t_171 = true := by decide +kernel
private def t_172 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨1,0⟩ ⟨21,-20⟩ ⟨162,26⟩ 3) (.leaf ⟨1,0⟩ ⟨19,-18⟩ ⟨138,24⟩ 4)) (.leafQ3 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨10,-26⟩ ⟨64,1⟩ 6) (.leafQ3 3))) (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨10,-11⟩ ⟨158,8⟩ 5) .skip) (.splitX2 (.leaf ⟨1,0⟩ ⟨17,-21⟩ ⟨172,0⟩ 3) (.leaf ⟨1,0⟩ ⟨10,-11⟩ ⟨212,-4⟩ 4))))
private theorem c_172 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-540672) (901120) (16384) (16384) t_172 = true := by decide +kernel
private def t_173 : TwoVarTree := .splitX3 t_171 t_172
private theorem c_173 : checkTwoVarTree true (-1015808) (229376) (32768) (32768) (-557056) (901120) (32768) (16384) t_173 = true := combine_splitX3 (by decide) c_171 c_172
private def t_174 : TwoVarTree := .skip
private theorem c_174 : checkTwoVarTree true (-950272) (229376) (32768) (32768) (-557056) (901120) (32768) (16384) t_174 = true := by decide +kernel
private def t_175 : TwoVarTree := .splitX2 t_173 t_174
private theorem c_175 : checkTwoVarTree true (-983040) (229376) (65536) (32768) (-557056) (901120) (32768) (16384) t_175 = true := combine_splitX2 (by decide) c_173 c_174
private def t_176 : TwoVarTree := .splitY2 t_170 t_175
private theorem c_176 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-557056) (901120) (32768) (16384) t_176 = true := combine_splitY2 (by decide) c_170 c_175
private def t_177 : TwoVarTree := .splitY3 t_165 t_176
private theorem c_177 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-557056) (884736) (32768) (32768) t_177 = true := combine_splitY3 (by decide) c_165 c_176
private def t_178 : TwoVarTree := .splitX3 t_138 t_177
private theorem c_178 : checkTwoVarTree true (-983040) (196608) (65536) (65536) (-589824) (884736) (65536) (32768) t_178 = true := combine_splitX3 (by decide) c_138 c_177
private def t_179 : TwoVarTree := .skip
private theorem c_179 : checkTwoVarTree true (-851968) (196608) (65536) (65536) (-589824) (884736) (65536) (32768) t_179 = true := by decide +kernel
private def t_180 : TwoVarTree := .splitX2 t_178 t_179
private theorem c_180 : checkTwoVarTree true (-917504) (196608) (131072) (65536) (-589824) (884736) (65536) (32768) t_180 = true := combine_splitX2 (by decide) c_178 c_179
private def t_181 : TwoVarTree := .splitY2 t_137 t_180
private theorem c_181 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-589824) (884736) (65536) (32768) t_181 = true := combine_splitY2 (by decide) c_137 c_180
private def t_182 : TwoVarTree := .splitY3 t_86 t_181
private theorem c_182 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-589824) (851968) (65536) (65536) t_182 = true := combine_splitY3 (by decide) c_86 c_181

def s3_tree_3 : TwoVarTree := t_182
theorem s3_cert_3 : checkTwoVarTree true (-917504) (131072) (131072) (131072) (-589824) (851968) (65536) (65536) s3_tree_3 = true := c_182

end DualSmale
