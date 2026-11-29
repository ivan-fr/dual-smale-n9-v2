import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))))
private theorem c_0 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-983040) (65536) (65536) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,-2⟩ ⟨45,-47⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨33,-44⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) .skip) (.leaf ⟨54,-8⟩ ⟨21,-29⟩ ⟨0,0⟩ 5)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨51,-70⟩ ⟨0,0⟩ 5)))))
private theorem c_1 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-983040) (65536) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨25,-46⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))))
private theorem c_2 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-983040) (65536) (65536) (65536) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨136,0⟩ ⟨69,-99⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨128,2⟩ ⟨69,-100⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitX3 .skip (.leaf ⟨83,98⟩ ⟨128,-8⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨41,45⟩ ⟨64,-6⟩ ⟨0,0⟩ 2))))) (.leaf ⟨120,-12⟩ ⟨55,-86⟩ ⟨0,0⟩ 7))
private theorem c_3 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-983040) (32768) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨64,-89⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.leaf ⟨69,100⟩ ⟨128,-4⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨31,49⟩ ⟨64,2⟩ ⟨0,0⟩ 2)) (.leaf ⟨64,0⟩ ⟨37,-52⟩ ⟨0,0⟩ 7)))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_4 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-983040) (98304) (65536) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-983040) (65536) (65536) (65536) t_5 = true := combine_splitY3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨35,68⟩ ⟨64,2⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨82,121⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨120,8⟩ ⟨56,-99⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨57,116⟩ ⟨128,6⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨64,0⟩ ⟨36,-53⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨71,-107⟩ ⟨0,0⟩ 3))) (.leaf ⟨37,47⟩ ⟨64,-4⟩ ⟨0,0⟩ 5))
private theorem c_6 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-983040) (32768) (65536) (32768) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨67,121⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨64,-4⟩ ⟨29,-55⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,8⟩ ⟨74,-111⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨61,101⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨73,-105⟩ ⟨0,0⟩ 4) (.leaf ⟨64,0⟩ ⟨36,-53⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨69,-108⟩ ⟨0,0⟩ 4))
private theorem c_7 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-983040) (98304) (65536) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-983040) (65536) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitY2 t_5 t_8
private theorem c_9 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-983040) (65536) (65536) (65536) t_9 = true := combine_splitY2 (by decide) c_5 c_8
private def t_10 : TwoVarTree := .splitX2 t_2 t_9
private theorem c_10 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-983040) (65536) (65536) (65536) t_10 = true := combine_splitX2 (by decide) c_2 c_9
private def t_11 : TwoVarTree := .splitY2 t_1 t_10
private theorem c_11 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-983040) (65536) (65536) (65536) t_11 = true := combine_splitY2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := .splitX2 t_0 t_11
private theorem c_12 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-983040) (65536) (65536) (65536) t_12 = true := combine_splitX2 (by decide) c_0 c_11
private def t_13 : TwoVarTree := .skip
private theorem c_13 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-1015808) (32768) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨37,92⟩ ⟨188,0⟩ ⟨0,1⟩ 4)))))) .skip)
private theorem c_14 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-1015808) (32768) (32768) (32768) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨32,67⟩ ⟨206,24⟩ ⟨0,1⟩ 5))))) (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨32,0⟩ ⟨7,-26⟩ ⟨0,0⟩ 5) (.leaf ⟨128,-4⟩ ⟨31,-124⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨34,125⟩ ⟨128,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨19,-127⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨28,-125⟩ ⟨0,0⟩ 3))))
private theorem c_15 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (16384) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨33,66⟩ ⟨206,24⟩ ⟨0,1⟩ 3) (.leaf ⟨23,84⟩ ⟨128,-8⟩ ⟨0,0⟩ 4)))))) (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨64,0⟩ ⟨14,-51⟩ ⟨0,0⟩ 4) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 4))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨21,59⟩ ⟨64,-16⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3))))
private theorem c_16 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (49152) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY3 t_15 t_16
private theorem c_17 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (32768) (32768) (32768) t_17 = true := combine_splitY3 (by decide) c_15 c_16
private def t_18 : TwoVarTree := .splitX2 t_14 t_17
private theorem c_18 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-1015808) (32768) (32768) (32768) t_18 = true := combine_splitX2 (by decide) c_14 c_17
private def t_19 : TwoVarTree := .splitY2 t_13 t_18
private theorem c_19 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-1015808) (32768) (32768) (32768) t_19 = true := combine_splitY2 (by decide) c_13 c_18
private def t_20 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_20 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-950272) (32768) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨19,-47⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨108,-8⟩ ⟨19,-66⟩ ⟨0,0⟩ 4) (.leaf ⟨108,6⟩ ⟨27,-74⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨98,-18⟩ ⟨11,-78⟩ ⟨0,0⟩ 3) (.leaf ⟨128,-22⟩ ⟨15,-116⟩ ⟨0,0⟩ 3))))
private theorem c_21 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-950272) (32768) (32768) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨104,-16⟩ ⟨17,-77⟩ ⟨0,0⟩ 4) (.leaf ⟨120,-18⟩ ⟨24,-113⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨64,4⟩ ⟨24,-63⟩ ⟨0,0⟩ 4) (.leaf ⟨112,2⟩ ⟨49,-140⟩ ⟨0,0⟩ 3)))
private theorem c_22 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (32768) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-950272) (32768) (32768) (32768) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-950272) (32768) (32768) (32768) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := .splitX3 t_19 t_24
private theorem c_25 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (32768) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_19 c_24
private def t_26 : TwoVarTree := .skip
private theorem c_26 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-1015808) (98304) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .skip
private theorem c_27 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-1015808) (98304) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨-5,85⟩ ⟨128,32⟩ ⟨0,0⟩ 4)))))) (.splitY2 (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨128,4⟩ ⟨52,-123⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 5))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨1,59⟩ ⟨64,10⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3))))
private theorem c_28 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (81920) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,70⟩ ⟨112,20⟩ ⟨0,0⟩ 4)))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 6))) (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨9,117⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 3) (.leaf ⟨9,101⟩ ⟨136,26⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 3) (.leaf ⟨15,91⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_29 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (114688) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-1015808) (98304) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitX2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-1015808) (98304) (32768) (32768) t_31 = true := combine_splitX2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitY2 t_26 t_31
private theorem c_32 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-1015808) (98304) (32768) (32768) t_32 = true := combine_splitY2 (by decide) c_26 c_31
private def t_33 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨10,-49⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.splitY2 (.leaf ⟨116,-18⟩ ⟨14,-69⟩ ⟨0,0⟩ 4) (.leaf ⟨128,-10⟩ ⟨20,-87⟩ ⟨0,0⟩ 4)) (.leaf ⟨64,0⟩ ⟨12,-37⟩ ⟨0,0⟩ 2))))
private theorem c_33 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-950272) (98304) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨19,-46⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨92,8⟩ ⟨20,-51⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨114,-2⟩ ⟨23,-70⟩ ⟨0,0⟩ 2)))) (.splitY2 (.leaf ⟨142,-16⟩ ⟨16,-89⟩ ⟨0,0⟩ 7) (.leaf ⟨52,-5⟩ ⟨6,-38⟩ ⟨0,0⟩ 5)))
private theorem c_34 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-950272) (98304) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨3,-39⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨116,-24⟩ ⟨5,-93⟩ ⟨0,0⟩ 4) (.leaf ⟨136,-16⟩ ⟨8,-115⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨18,71⟩ ⟨64,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨128,-10⟩ ⟨16,-127⟩ ⟨0,0⟩ 3)))
private theorem c_35 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-950272) (98304) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-950272) (98304) (32768) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨92,0⟩ ⟨18,-71⟩ ⟨0,0⟩ 4) (.leaf ⟨33,135⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,20⟩ ⟨63,-123⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨64,0⟩ ⟨12,-63⟩ ⟨0,0⟩ 3) (.leaf ⟨25,1⟩ ⟨15,-35⟩ ⟨0,0⟩ 4)))
private theorem c_37 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-950272) (98304) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitX2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-950272) (98304) (32768) (32768) t_38 = true := combine_splitX2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitY2 t_33 t_38
private theorem c_39 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-950272) (98304) (32768) (32768) t_39 = true := combine_splitY2 (by decide) c_33 c_38
private def t_40 : TwoVarTree := .splitX3 t_32 t_39
private theorem c_40 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (98304) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_32 c_39
private def t_41 : TwoVarTree := .splitY3 t_25 t_40
private theorem c_41 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-983040) (65536) (65536) (65536) t_41 = true := combine_splitY3 (by decide) c_25 c_40
private def t_42 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨136,2⟩ ⟨49,-105⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨17,128⟩ ⟨112,32⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 .skip (.leaf ⟨128,24⟩ ⟨70,-101⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨64,-4⟩ ⟨27,-58⟩ ⟨0,0⟩ 3))))) (.leaf ⟨128,0⟩ ⟨33,-74⟩ ⟨0,0⟩ 4))
private theorem c_42 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-983040) (32768) (65536) (32768) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨9,33⟩ ⟨32,5⟩ ⟨0,0⟩ 7)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨64,4⟩ ⟨33,-58⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨63,109⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))) (.splitX2 (.leaf ⟨82,119⟩ ⟨112,-18⟩ ⟨0,0⟩ 4) (.leaf ⟨128,-4⟩ ⟨64,-115⟩ ⟨0,0⟩ 3)))
private theorem c_43 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-983040) (98304) (65536) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitY3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-983040) (65536) (65536) (65536) t_44 = true := combine_splitY3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨72,12⟩ ⟨31,-52⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨64,4⟩ ⟨23,-51⟩ ⟨0,0⟩ 5))) (.splitY3 (.splitX3 .skip (.leaf ⟨132,12⟩ ⟨46,-121⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨38,119⟩ ⟨128,-2⟩ ⟨0,0⟩ 5))))
private theorem c_45 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-1015808) (32768) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨19,58⟩ ⟨64,8⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨112,-8⟩ ⟨44,-117⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨26,103⟩ ⟨128,24⟩ ⟨0,0⟩ 4)) (.leaf ⟨23,104⟩ ⟨128,20⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨35,94⟩ ⟨128,10⟩ ⟨0,0⟩ 4)) (.leaf ⟨56,85⟩ ⟨128,-26⟩ ⟨0,0⟩ 3))))
private theorem c_46 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-1015808) (32768) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-1015808) (32768) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := (.splitX2 (.leaf ⟨62,123⟩ ⟨128,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨112,8⟩ ⟨68,-117⟩ ⟨0,0⟩ 2))
private theorem c_48 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-950272) (32768) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitX3 t_47 t_48
private theorem c_49 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-983040) (32768) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_47 c_48
private def t_50 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨43,-120⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 5)))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,4⟩ ⟨58,-117⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨-1,58⟩ ⟨64,30⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨48,0⟩ ⟨27,-58⟩ ⟨0,0⟩ 4)) (.leaf ⟨112,8⟩ ⟨71,-133⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨33,85⟩ ⟨128,4⟩ ⟨0,0⟩ 3)))))
private theorem c_50 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-1015808) (98304) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX2 (.leaf ⟨57,108⟩ ⟨128,-16⟩ ⟨0,0⟩ 4) (.leaf ⟨29,90⟩ ⟨128,14⟩ ⟨0,0⟩ 3))
private theorem c_51 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-950272) (98304) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX3 t_50 t_51
private theorem c_52 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-983040) (98304) (65536) (32768) t_52 = true := combine_splitX3 (by decide) c_50 c_51
private def t_53 : TwoVarTree := .splitY3 t_49 t_52
private theorem c_53 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-983040) (65536) (65536) (65536) t_53 = true := combine_splitY3 (by decide) c_49 c_52
private def t_54 : TwoVarTree := .splitY2 t_44 t_53
private theorem c_54 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-983040) (65536) (65536) (65536) t_54 = true := combine_splitY2 (by decide) c_44 c_53
private def t_55 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨53,104⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨37,105⟩ ⟨128,16⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨61,-112⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨49,82⟩ ⟨128,-2⟩ ⟨0,0⟩ 4) (.leaf ⟨96,10⟩ ⟨85,-124⟩ ⟨0,0⟩ 4))) (.leaf ⟨112,4⟩ ⟨89,-126⟩ ⟨0,0⟩ 4))
private theorem c_55 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (32768) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨25,105⟩ ⟨128,30⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨14,35⟩ ⟨48,4⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨64,0⟩ ⟨31,-56⟩ ⟨0,0⟩ 4) (.leaf ⟨112,2⟩ ⟨79,-129⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨30,71⟩ ⟨112,14⟩ ⟨0,0⟩ 3)) (.leaf ⟨48,2⟩ ⟨39,-56⟩ ⟨0,0⟩ 3)))) (.leaf ⟨39,88⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨128,0⟩ ⟨65,-110⟩ ⟨0,0⟩ 2))
private theorem c_56 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (98304) (65536) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-983040) (65536) (65536) (65536) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨60,-113⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨61,-113⟩ ⟨0,0⟩ 5)) (.leaf ⟨43,84⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,-8⟩ ⟨75,-157⟩ ⟨0,0⟩ 5)) (.leaf ⟨96,10⟩ ⟨109,-144⟩ ⟨0,0⟩ 3))
private theorem c_58 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (32768) (65536) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨112,4⟩ ⟨77,-130⟩ ⟨0,0⟩ 3) (.leaf ⟨29,80⟩ ⟨128,24⟩ ⟨0,0⟩ 2)) (.leaf ⟨96,-8⟩ ⟨68,-129⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨47,79⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨96,4⟩ ⟨80,-129⟩ ⟨0,0⟩ 2))) (.leaf ⟨43,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,0⟩ ⟨77,-140⟩ ⟨0,0⟩ 5)) (.leaf ⟨48,0⟩ ⟨51,-88⟩ ⟨0,0⟩ 5))
private theorem c_59 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (98304) (65536) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitY3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-983040) (65536) (65536) (65536) t_60 = true := combine_splitY3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-983040) (65536) (65536) (65536) t_61 = true := combine_splitY2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .splitX2 t_54 t_61
private theorem c_62 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-983040) (65536) (65536) (65536) t_62 = true := combine_splitX2 (by decide) c_54 c_61
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨28,111⟩ ⟨128,18⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨112,2⟩ ⟨57,-121⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨41,77⟩ ⟨202,16⟩ ⟨0,1⟩ 4)) (.leaf ⟨112,20⟩ ⟨75,-122⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨33,76⟩ ⟨204,32⟩ ⟨0,1⟩ 4)) (.leaf ⟨112,0⟩ ⟨55,-138⟩ ⟨0,0⟩ 3))))
private theorem c_63 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-1015808) (32768) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨37,40⟩ ⟨64,-24⟩ ⟨0,0⟩ 5) (.leaf ⟨31,85⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨12,93⟩ ⟨128,42⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨10,97⟩ ⟨128,24⟩ ⟨0,0⟩ 7) (.leaf ⟨15,86⟩ ⟨128,20⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,-4⟩ ⟨57,-134⟩ ⟨0,0⟩ 3)))
private theorem c_64 : checkTwoVarTree true (704512) (729088) (16384) (8192) (-1015808) (32768) (32768) (32768) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,46⟩ ⟨64,0⟩ ⟨0,0⟩ 5) (.leaf ⟨96,4⟩ ⟨78,-135⟩ ⟨0,0⟩ 2)) (.leaf ⟨19,93⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_65 : checkTwoVarTree true (704512) (745472) (16384) (8192) (-1015808) (32768) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-1015808) (32768) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_63 t_66
private theorem c_67 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-1015808) (32768) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_63 c_66
private def t_68 : TwoVarTree := (.leaf ⟨51,92⟩ ⟨128,0⟩ ⟨0,0⟩ 6)
private theorem c_68 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-950272) (32768) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitX3 t_67 t_68
private theorem c_69 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (32768) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,16⟩ ⟨72,-121⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨96,-12⟩ ⟨38,-137⟩ ⟨0,0⟩ 4))) (.leaf ⟨39,83⟩ ⟨128,-2⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨27,79⟩ ⟨128,12⟩ ⟨0,0⟩ 4))) (.leaf ⟨96,-16⟩ ⟨37,-137⟩ ⟨0,0⟩ 5))))
private theorem c_70 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-1015808) (98304) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨112,8⟩ ⟨74,-135⟩ ⟨0,0⟩ 6) (.leaf ⟨96,10⟩ ⟨69,-133⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,6⟩ ⟨75,-134⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨31,72⟩ ⟨128,-4⟩ ⟨0,0⟩ 3)) (.leaf ⟨48,-4⟩ ⟨29,-75⟩ ⟨0,0⟩ 3)))
private theorem c_71 : checkTwoVarTree true (704512) (729088) (16384) (8192) (-1015808) (98304) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨96,6⟩ ⟨79,-135⟩ ⟨0,0⟩ 4) (.leaf ⟨104,-4⟩ ⟨77,-173⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,4⟩ ⟨80,-151⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨31,69⟩ ⟨128,4⟩ ⟨0,0⟩ 4) (.leaf ⟨35,58⟩ ⟨128,-12⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,12⟩ ⟨101,-150⟩ ⟨0,0⟩ 2)))
private theorem c_72 : checkTwoVarTree true (704512) (745472) (16384) (8192) (-1015808) (98304) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-1015808) (98304) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX2 t_70 t_73
private theorem c_74 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-1015808) (98304) (32768) (32768) t_74 = true := combine_splitX2 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨46,-119⟩ ⟨0,0⟩ 3)
private theorem c_75 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-950272) (98304) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (98304) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY3 t_69 t_76
private theorem c_77 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-983040) (65536) (65536) (65536) t_77 = true := combine_splitY3 (by decide) c_69 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨29,72⟩ ⟨198,32⟩ ⟨0,1⟩ 5) (.leaf ⟨48,6⟩ ⟨36,-61⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,-18⟩ ⟨21,-139⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨29,67⟩ ⟨200,40⟩ ⟨0,1⟩ 5) (.leaf ⟨96,-2⟩ ⟨52,-137⟩ ⟨0,0⟩ 4)) (.leaf ⟨48,12⟩ ⟨43,-61⟩ ⟨0,0⟩ 3)))
private theorem c_78 : checkTwoVarTree true (671744) (761856) (16384) (8192) (-1015808) (32768) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨7,22⟩ ⟨32,0⟩ ⟨0,0⟩ 5) (.leaf ⟨96,12⟩ ⟨73,-147⟩ ⟨0,0⟩ 2)) (.leaf ⟨29,88⟩ ⟨128,0⟩ ⟨0,0⟩ 7))
private theorem c_79 : checkTwoVarTree true (671744) (778240) (16384) (8192) (-1015808) (32768) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (671744) (770048) (16384) (16384) (-1015808) (32768) (32768) (32768) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨31,74⟩ ⟨136,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨96,8⟩ ⟨88,-151⟩ ⟨0,0⟩ 6)) (.leaf ⟨80,-2⟩ ⟨61,-148⟩ ⟨0,0⟩ 4))
private theorem c_81 : checkTwoVarTree true (704512) (770048) (16384) (16384) (-1015808) (32768) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX2 t_80 t_81
private theorem c_82 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-1015808) (32768) (32768) (32768) t_82 = true := combine_splitX2 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.leaf ⟨15,34⟩ ⟨74,2⟩ ⟨0,0⟩ 7)
private theorem c_83 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-950272) (32768) (32768) (32768) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (32768) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨29,67⟩ ⟨216,42⟩ ⟨0,1⟩ 5) (.leaf ⟨96,14⟩ ⟨71,-137⟩ ⟨0,0⟩ 4)) (.leaf ⟨48,-10⟩ ⟨11,-77⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨8,41⟩ ⟨64,6⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,69⟩ ⟨112,30⟩ ⟨0,0⟩ 4)) (.leaf ⟨96,22⟩ ⟨87,-138⟩ ⟨0,0⟩ 3)))
private theorem c_85 : checkTwoVarTree true (671744) (761856) (16384) (8192) (-1015808) (98304) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,71⟩ ⟨112,32⟩ ⟨0,0⟩ 4) (.leaf ⟨15,60⟩ ⟨112,12⟩ ⟨0,0⟩ 3)) (.leaf ⟨23,64⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨8,29⟩ ⟨52,0⟩ ⟨0,0⟩ 4) (.leaf ⟨19,60⟩ ⟨120,4⟩ ⟨0,0⟩ 3)) (.leaf ⟨48,-6⟩ ⟨19,-93⟩ ⟨0,0⟩ 3)))
private theorem c_86 : checkTwoVarTree true (671744) (778240) (16384) (8192) (-1015808) (98304) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (671744) (770048) (16384) (16384) (-1015808) (98304) (32768) (32768) t_87 = true := combine_splitY2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨56,-4⟩ ⟨38,-99⟩ ⟨0,0⟩ 6) (.leaf ⟨80,-4⟩ ⟨57,-148⟩ ⟨0,0⟩ 5)) (.leaf ⟨33,54⟩ ⟨138,-22⟩ ⟨0,0⟩ 3))
private theorem c_88 : checkTwoVarTree true (704512) (770048) (16384) (16384) (-1015808) (98304) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitX2 t_87 t_88
private theorem c_89 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-1015808) (98304) (32768) (32768) t_89 = true := combine_splitX2 (by decide) c_87 c_88
private def t_90 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 2)
private theorem c_90 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-950272) (98304) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (98304) (65536) (32768) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := .splitY3 t_84 t_91
private theorem c_92 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-983040) (65536) (65536) (65536) t_92 = true := combine_splitY3 (by decide) c_84 c_91
private def t_93 : TwoVarTree := .splitY2 t_77 t_92
private theorem c_93 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-983040) (65536) (65536) (65536) t_93 = true := combine_splitY2 (by decide) c_77 c_92
private def t_94 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨48,2⟩ ⟨37,-73⟩ ⟨0,0⟩ 4) (.leaf ⟨80,-2⟩ ⟨65,-147⟩ ⟨0,0⟩ 3)) (.leaf ⟨23,44⟩ ⟨118,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨29,40⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨80,-8⟩ ⟨46,-145⟩ ⟨0,0⟩ 4) (.leaf ⟨2,3⟩ ⟨8,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨23,47⟩ ⟨142,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,22⟩ ⟨65,16⟩ ⟨0,0⟩ 3)))
private theorem c_94 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-983040) (65536) (65536) (65536) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨25,47⟩ ⟨132,4⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨15,24⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨25,43⟩ ⟨140,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨15,24⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_95 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-983040) (65536) (65536) (65536) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitY2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-983040) (65536) (65536) (65536) t_96 = true := combine_splitY2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitX2 t_93 t_96
private theorem c_97 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-983040) (65536) (65536) (65536) t_97 = true := combine_splitX2 (by decide) c_93 c_96
private def t_98 : TwoVarTree := .splitY2 t_62 t_97
private theorem c_98 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-983040) (65536) (65536) (65536) t_98 = true := combine_splitY2 (by decide) c_62 c_97
private def t_99 : TwoVarTree := .splitX2 t_41 t_98
private theorem c_99 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-983040) (65536) (65536) (65536) t_99 = true := combine_splitX2 (by decide) c_41 c_98
private def t_100 : TwoVarTree := .splitY2 t_12 t_99
private theorem c_100 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-983040) (65536) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_12 c_99
private def t_101 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)))
private theorem c_101 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-851968) (65536) (65536) (65536) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-917504) (65536) (131072) (65536) t_102 = true := combine_splitX3 (by decide) c_100 c_101

def s3_tree_220 : TwoVarTree := t_102
theorem s3_cert_220 : checkTwoVarTree true (655360) (655360) (131072) (131072) (-917504) (65536) (131072) (65536) s3_tree_220 = true := c_102

end DualSmale
