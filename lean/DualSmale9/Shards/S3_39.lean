import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_0 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (688128) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_1 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (671744) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨41,-92⟩ 3) (.leaf ⟨41,107⟩ ⟨0,0⟩ ⟨128,-4⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 4) (.leaf ⟨40,99⟩ ⟨0,0⟩ ⟨128,-2⟩ 4)))) (.splitX3 (.leaf ⟨47,133⟩ ⟨0,0⟩ ⟨128,18⟩ 3) (.leaf ⟨112,2⟩ ⟨0,0⟩ ⟨49,-121⟩ 6)))
private theorem c_2 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (622592) (704512) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 2) (.leaf ⟨56,10⟩ ⟨0,0⟩ ⟨36,-61⟩ 4)) (.splitX3 (.leaf ⟨-1,0⟩ ⟨62,-3⟩ ⟨0,0⟩ 2) (.leaf ⟨56,-4⟩ ⟨0,0⟩ ⟨22,-69⟩ 4)))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨37,74⟩ ⟨0,1⟩ ⟨208,26⟩ 7)) .skip))) (.splitX3 (.leaf ⟨130,-18⟩ ⟨0,0⟩ ⟨38,-131⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-121⟩ 3)))
private theorem c_3 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (622592) (704512) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (704512) (32768) (16384) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitY3 t_1 t_4
private theorem c_5 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (688128) (32768) (32768) t_5 = true := combine_splitY3 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitX3 t_0 t_5
private theorem c_6 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (589824) (688128) (65536) (32768) t_6 = true := combine_splitX3 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5)) (.splitX3 (.leaf ⟨43,89⟩ ⟨0,1⟩ ⟨156,0⟩ 7) (.leaf ⟨48,119⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_7 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (737280) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨45,-120⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨16,-127⟩ 3)) (.splitX2 .skip (.splitX3 (.leaf ⟨112,-12⟩ ⟨0,0⟩ ⟨19,-128⟩ 6) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 3)))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨19,-127⟩ 4)))
private theorem c_8 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (557056) (770048) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-128⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨17,-127⟩ 3))) (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨11,-128⟩ 3) (.splitY3 (.leaf ⟨24,85⟩ ⟨0,0⟩ ⟨128,-4⟩ 2) (.leaf ⟨20,73⟩ ⟨0,0⟩ ⟨128,-6⟩ 3))))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 3) (.splitY3 (.leaf ⟨25,85⟩ ⟨0,1⟩ ⟨208,8⟩ 3) (.leaf ⟨13,88⟩ ⟨0,0⟩ ⟨144,0⟩ 5))))
private theorem c_9 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (557056) (770048) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (770048) (32768) (16384) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY3 t_7 t_10
private theorem c_11 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (557056) (753664) (32768) (32768) t_11 = true := combine_splitY3 (by decide) c_7 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 3) (.splitY3 (.leaf ⟨15,42⟩ ⟨0,0⟩ ⟨64,0⟩ 3) (.leaf ⟨96,22⟩ ⟨0,0⟩ ⟨82,-139⟩ 4))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨15,-62⟩ 3) (.splitY3 (.leaf ⟨8,21⟩ ⟨0,0⟩ ⟨32,0⟩ 3) (.leaf ⟨1,72⟩ ⟨0,0⟩ ⟨112,34⟩ 4))))
private theorem c_12 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (622592) (737280) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 4))) (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 3) (.leaf ⟨14,43⟩ ⟨0,0⟩ ⟨64,0⟩ 6)))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-124⟩ 3) (.splitY3 (.leaf ⟨22,77⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨9,29⟩ ⟨0,0⟩ ⟨56,0⟩ 7))))
private theorem c_13 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (622592) (737280) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitY2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (737280) (32768) (16384) t_14 = true := combine_splitY2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨41,-142⟩ 4) (.leaf ⟨22,57⟩ ⟨0,1⟩ ⟨218,32⟩ 4)) (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨19,30⟩ ⟨0,0⟩ ⟨64,-16⟩ 5)) (.splitX2 .skip (.leaf ⟨15,30⟩ ⟨0,0⟩ ⟨64,-12⟩ 5))) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨21,20⟩ ⟨1,0⟩ ⟨168,-38⟩ 2) (.leaf ⟨19,19⟩ ⟨1,0⟩ ⟨168,-24⟩ 3))) (.splitX2 .skip (.leaf ⟨15,29⟩ ⟨0,0⟩ ⟨64,0⟩ 7)))))
private theorem c_15 : checkTwoVarTree true (-1015808) (294912) (32768) (32768) (622592) (770048) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.leaf ⟨19,85⟩ ⟨0,0⟩ ⟨132,2⟩ 4) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-126⟩ 3) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-126⟩ 3) (.leaf ⟨31,73⟩ ⟨0,0⟩ ⟨144,-4⟩ 6))))
private theorem c_16 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (606208) (770048) (16384) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨21,30⟩ ⟨0,0⟩ ⟨64,-18⟩ 5) (.leaf ⟨43,60⟩ ⟨0,0⟩ ⟨128,-36⟩ 5)) (.splitX2 (.leaf ⟨15,30⟩ ⟨0,0⟩ ⟨64,-12⟩ 5) (.leaf ⟨31,60⟩ ⟨0,0⟩ ⟨128,-24⟩ 5)))
private theorem c_17 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (638976) (761856) (16384) (8192) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨16,19⟩ ⟨1,0⟩ ⟨150,0⟩ 3) (.leaf ⟨17,21⟩ ⟨1,0⟩ ⟨166,0⟩ 3)) (.splitX3 (.leaf ⟨14,23⟩ ⟨1,0⟩ ⟨152,16⟩ 4) .skip)) (.splitX2 (.leaf ⟨11,63⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨12,63⟩ ⟨0,0⟩ ⟨128,0⟩ 7)))
private theorem c_18 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (638976) (778240) (16384) (8192) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (638976) (770048) (16384) (16384) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_16 t_19
private theorem c_20 : checkTwoVarTree true (-950272) (294912) (32768) (32768) (622592) (770048) (32768) (16384) t_20 = true := combine_splitX3 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .splitX2 t_15 t_20
private theorem c_21 : checkTwoVarTree true (-983040) (294912) (65536) (32768) (622592) (770048) (32768) (16384) t_21 = true := combine_splitX2 (by decide) c_15 c_20
private def t_22 : TwoVarTree := (.splitY3 (.leaf ⟨22,50⟩ ⟨0,1⟩ ⟨194,28⟩ 4) (.splitY2 (.leaf ⟨11,29⟩ ⟨0,0⟩ ⟨56,-12⟩ 6) (.splitX2 .skip (.splitX3 (.leaf ⟨8,14⟩ ⟨1,0⟩ ⟨146,2⟩ 3) (.leaf ⟨8,13⟩ ⟨1,0⟩ ⟨150,2⟩ 3)))))
private theorem c_22 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (606208) (770048) (16384) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨12,61⟩ ⟨0,0⟩ ⟨128,16⟩ 7)) (.leaf ⟨7,31⟩ ⟨0,0⟩ ⟨64,0⟩ 6)) (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨9,17⟩ ⟨1,0⟩ ⟨150,4⟩ 3) (.leaf ⟨11,16⟩ ⟨1,0⟩ ⟨160,4⟩ 2))) (.splitX2 .skip (.leaf ⟨10,15⟩ ⟨1,0⟩ ⟨158,0⟩ 5))))
private theorem c_23 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (638976) (770048) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (-1015808) (360448) (32768) (32768) (622592) (770048) (32768) (16384) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨28,-125⟩ 3) (.splitY2 (.leaf ⟨23,58⟩ ⟨0,0⟩ ⟨112,-24⟩ 6) (.splitX2 (.leaf ⟨12,19⟩ ⟨1,0⟩ ⟨160,0⟩ 5) (.leaf ⟨10,21⟩ ⟨1,0⟩ ⟨162,16⟩ 7))))
private theorem c_25 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (606208) (770048) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨11,61⟩ ⟨0,0⟩ ⟨128,14⟩ 7) (.leaf ⟨13,61⟩ ⟨0,0⟩ ⟨128,8⟩ 7)) (.leaf ⟨15,62⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨18,21⟩ ⟨1,0⟩ ⟨188,-18⟩ 5) (.leaf ⟨17,25⟩ ⟨1,0⟩ ⟨194,2⟩ 6)) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨18,21⟩ ⟨1,0⟩ ⟨208,-8⟩ 4))))
private theorem c_26 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (638976) (770048) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX3 t_25 t_26
private theorem c_27 : checkTwoVarTree true (-950272) (360448) (32768) (32768) (622592) (770048) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_25 c_26
private def t_28 : TwoVarTree := .splitX2 t_24 t_27
private theorem c_28 : checkTwoVarTree true (-983040) (360448) (65536) (32768) (622592) (770048) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_24 c_27
private def t_29 : TwoVarTree := .splitY2 t_21 t_28
private theorem c_29 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (770048) (32768) (16384) t_29 = true := combine_splitY2 (by decide) c_21 c_28
private def t_30 : TwoVarTree := .splitY3 t_14 t_29
private theorem c_30 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (622592) (753664) (32768) (32768) t_30 = true := combine_splitY3 (by decide) c_14 c_29
private def t_31 : TwoVarTree := .splitX3 t_11 t_30
private theorem c_31 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (589824) (753664) (65536) (32768) t_31 = true := combine_splitX3 (by decide) c_11 c_30
private def t_32 : TwoVarTree := .splitY3 t_6 t_31
private theorem c_32 : checkTwoVarTree true (-983040) (327680) (65536) (65536) (589824) (720896) (65536) (65536) t_32 = true := combine_splitY3 (by decide) c_6 c_31
private def t_33 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_33 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (557056) (688128) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨47,55⟩ ⟨0,0⟩ ⟨64,-16⟩ 3) (.leaf ⟨112,4⟩ ⟨0,0⟩ ⟨51,-120⟩ 7)) (.splitX3 (.leaf ⟨61,126⟩ ⟨0,0⟩ ⟨128,2⟩ 3) .skip)) (.splitX2 (.splitX3 (.leaf ⟨15,60⟩ ⟨0,0⟩ ⟨64,10⟩ 4) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨11,-30⟩ 3)) (.splitX3 (.leaf ⟨57,110⟩ ⟨0,0⟩ ⟨128,-10⟩ 4) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨23,-60⟩ 3)))))
private theorem c_34 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (622592) (688128) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitX3 t_33 t_34
private theorem c_35 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (589824) (688128) (65536) (32768) t_35 = true := combine_splitX3 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5) (.splitX2 (.splitX3 (.leaf ⟨48,0⟩ ⟨0,0⟩ ⟨17,-41⟩ 3) (.leaf ⟨25,59⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitX3 (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨35,-98⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 3))))
private theorem c_36 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (557056) (737280) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨15,127⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 4)) .skip) (.splitX2 (.splitX3 (.leaf ⟨15,127⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitY3 (.leaf ⟨104,0⟩ ⟨0,0⟩ ⟨31,-142⟩ 3) (.leaf ⟨15,88⟩ ⟨0,0⟩ ⟨144,0⟩ 5))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,-127⟩ 3) (.splitY3 (.leaf ⟨112,-16⟩ ⟨0,0⟩ ⟨14,-157⟩ 3) .skip))))
private theorem c_37 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (557056) (770048) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY3 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (557056) (753664) (32768) (32768) t_38 = true := combine_splitY3 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 3) (.splitY3 (.leaf ⟨17,42⟩ ⟨0,0⟩ ⟨64,-2⟩ 3) (.leaf ⟨19,88⟩ ⟨0,0⟩ ⟨144,16⟩ 4))) .skip)
private theorem c_39 : checkTwoVarTree true (-851968) (294912) (65536) (32768) (622592) (737280) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 3) (.splitY3 (.leaf ⟨25,43⟩ ⟨0,0⟩ ⟨80,-8⟩ 4) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨17,36⟩ ⟨1,0⟩ ⟨184,24⟩ 3) (.leaf ⟨17,38⟩ ⟨1,0⟩ ⟨192,24⟩ 3)) .skip) (.leaf ⟨35,59⟩ ⟨0,0⟩ ⟨128,-20⟩ 4)))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨35,-123⟩ 3) .skip))
private theorem c_40 : checkTwoVarTree true (-851968) (360448) (65536) (32768) (622592) (737280) (32768) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (622592) (737280) (32768) (16384) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨96,0⟩ ⟨0,0⟩ ⟨50,-141⟩ 6) (.splitY2 .skip (.splitX2 (.leaf ⟨23,37⟩ ⟨1,0⟩ ⟨208,-16⟩ 5) .skip))) .skip) .skip) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨13,28⟩ ⟨0,0⟩ ⟨48,-16⟩ 5) (.splitY2 (.splitX2 (.leaf ⟨23,58⟩ ⟨0,0⟩ ⟨112,-24⟩ 4) .skip) (.splitX2 (.leaf ⟨12,27⟩ ⟨1,0⟩ ⟨188,20⟩ 5) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨16,61⟩ ⟨0,0⟩ ⟨128,8⟩ 6) .skip) (.leaf ⟨16,61⟩ ⟨0,0⟩ ⟨128,0⟩ 7)) (.splitY2 .skip (.leaf ⟨13,64⟩ ⟨0,0⟩ ⟨128,0⟩ 5)))) .skip))
private theorem c_42 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (622592) (770048) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY3 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (622592) (753664) (32768) (32768) t_43 = true := combine_splitY3 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_38 t_43
private theorem c_44 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (589824) (753664) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_38 c_43
private def t_45 : TwoVarTree := .splitY3 t_35 t_44
private theorem c_45 : checkTwoVarTree true (-851968) (327680) (65536) (65536) (589824) (720896) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_35 c_44
private def t_46 : TwoVarTree := .splitX2 t_32 t_45
private theorem c_46 : checkTwoVarTree true (-917504) (327680) (131072) (65536) (589824) (720896) (65536) (65536) t_46 = true := combine_splitX2 (by decide) c_32 c_45
private def t_47 : TwoVarTree := (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX3 (.leaf ⟨100,0⟩ ⟨0,0⟩ ⟨46,-81⟩ 3) (.leaf ⟨112,-2⟩ ⟨0,0⟩ ⟨58,-119⟩ 4)) (.splitX3 (.leaf ⟨112,-4⟩ ⟨0,0⟩ ⟨44,-125⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨42,-121⟩ 2)))))
private theorem c_47 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (589824) (688128) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (589824) (688128) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitY3 (.splitX2 .skip (.splitX3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨120,-4⟩ ⟨0,0⟩ ⟨63,-143⟩ 4))) (.splitX3 (.leaf ⟨19,45⟩ ⟨0,0⟩ ⟨64,-4⟩ 6) (.leaf ⟨38,81⟩ ⟨0,0⟩ ⟨128,0⟩ 6))))
private theorem c_49 : checkTwoVarTree true (-950272) (475136) (32768) (16384) (589824) (688128) (65536) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.splitX2 .skip (.splitY3 (.splitY2 (.splitX3 (.leaf ⟨-7,-5⟩ ⟨136,-48⟩ ⟨7,14⟩ 5) (.leaf ⟨-1,-1⟩ ⟨65,0⟩ ⟨0,0⟩ 5)) .skip) (.splitX3 (.leaf ⟨25,69⟩ ⟨0,1⟩ ⟨164,16⟩ 5) (.leaf ⟨19,41⟩ ⟨0,0⟩ ⟨64,0⟩ 4)))))
private theorem c_50 : checkTwoVarTree true (-950272) (507904) (32768) (16384) (589824) (688128) (65536) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (589824) (688128) (65536) (32768) t_51 = true := combine_splitY2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitX2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (589824) (688128) (65536) (32768) t_52 = true := combine_splitX2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := .splitY2 t_47 t_52
private theorem c_53 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (589824) (688128) (65536) (32768) t_53 = true := combine_splitY2 (by decide) c_47 c_52
private def t_54 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 (.leaf ⟨126,8⟩ ⟨0,0⟩ ⟨56,-119⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-126⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨13,-127⟩ 3) (.splitY3 (.leaf ⟨21,87⟩ ⟨0,0⟩ ⟨144,4⟩ 4) (.leaf ⟨14,59⟩ ⟨0,1⟩ ⟨176,16⟩ 4)))))
private theorem c_54 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (557056) (753664) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (-1015808) (491520) (32768) (32768) (557056) (753664) (32768) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨38,105⟩ ⟨0,0⟩ ⟨128,2⟩ 4) (.leaf ⟨23,73⟩ ⟨0,1⟩ ⟨152,0⟩ 6))) (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨-1,0⟩ ⟨61,-3⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨25,-125⟩ 2)) .skip)))
private theorem c_56 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (557056) (737280) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,44⟩ ⟨0,0⟩ ⟨66,14⟩ 3) (.splitX2 .skip (.leaf ⟨11,18⟩ ⟨1,0⟩ ⟨146,-14⟩ 4))) (.leaf ⟨-3,53⟩ ⟨0,1⟩ ⟨152,44⟩ 4)) (.splitY3 (.leaf ⟨6,45⟩ ⟨0,0⟩ ⟨82,4⟩ 4) (.splitY2 (.splitX2 .skip (.leaf ⟨8,15⟩ ⟨1,0⟩ ⟨156,20⟩ 5)) (.leaf ⟨6,16⟩ ⟨1,0⟩ ⟨156,16⟩ 6))))
private theorem c_57 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (557056) (770048) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (-950272) (491520) (32768) (32768) (557056) (753664) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_55 t_58
private theorem c_59 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (557056) (753664) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_55 c_58
private def t_60 : TwoVarTree := .splitY2 t_54 t_59
private theorem c_60 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (557056) (753664) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_54 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-124⟩ 3) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨39,-122⟩ 2) (.splitY2 (.leaf ⟨22,59⟩ ⟨0,0⟩ ⟨128,-4⟩ 5) (.leaf ⟨3,30⟩ ⟨0,0⟩ ⟨64,12⟩ 6))))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨18,73⟩ ⟨0,0⟩ ⟨128,4⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-124⟩ 3)) (.splitY3 (.leaf ⟨21,58⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨18,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))))
private theorem c_61 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (622592) (737280) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree true (-1015808) (425984) (32768) (32768) (622592) (770048) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨12,19⟩ ⟨1,0⟩ ⟨152,0⟩ 5) (.leaf ⟨8,23⟩ ⟨1,0⟩ ⟨160,16⟩ 5)) (.splitX2 (.leaf ⟨12,19⟩ ⟨1,0⟩ ⟨164,-4⟩ 4) (.leaf ⟨8,21⟩ ⟨1,0⟩ ⟨154,24⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨8,19⟩ ⟨1,0⟩ ⟨156,16⟩ 5) (.leaf ⟨8,19⟩ ⟨1,0⟩ ⟨176,16⟩ 6)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4)))
private theorem c_63 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (606208) (770048) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitY3 (.leaf ⟨15,62⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4))
private theorem c_64 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (638976) (770048) (16384) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitX3 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-950272) (425984) (32768) (32768) (622592) (770048) (32768) (16384) t_65 = true := combine_splitX3 (by decide) c_63 c_64
private def t_66 : TwoVarTree := .splitX2 t_62 t_65
private theorem c_66 : checkTwoVarTree true (-983040) (425984) (65536) (32768) (622592) (770048) (32768) (16384) t_66 = true := combine_splitX2 (by decide) c_62 c_65
private def t_67 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨25,58⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3))))
private theorem c_67 : checkTwoVarTree true (-983040) (491520) (65536) (32768) (622592) (770048) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (622592) (770048) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := .splitY3 t_61 t_68
private theorem c_69 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (622592) (753664) (32768) (32768) t_69 = true := combine_splitY3 (by decide) c_61 c_68
private def t_70 : TwoVarTree := .splitX3 t_60 t_69
private theorem c_70 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (589824) (753664) (65536) (32768) t_70 = true := combine_splitX3 (by decide) c_60 c_69
private def t_71 : TwoVarTree := .splitY3 t_53 t_70
private theorem c_71 : checkTwoVarTree true (-983040) (458752) (65536) (65536) (589824) (720896) (65536) (65536) t_71 = true := combine_splitY3 (by decide) c_53 c_70
private def t_72 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_72 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (688128) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_73 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (671744) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨43,99⟩ ⟨0,0⟩ ⟨128,-6⟩ 5) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨11,-30⟩ 2)) (.splitX3 (.leaf ⟨7,26⟩ ⟨0,0⟩ ⟨32,3⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨46,-119⟩ 2))) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 3) (.leaf ⟨20,41⟩ ⟨0,0⟩ ⟨64,0⟩ 8)) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 3) (.leaf ⟨41,82⟩ ⟨0,0⟩ ⟨128,0⟩ 6))))
private theorem c_74 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (704512) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitY3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (688128) (32768) (32768) t_75 = true := combine_splitY3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX3 t_72 t_75
private theorem c_76 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (589824) (688128) (65536) (32768) t_76 = true := combine_splitX3 (by decide) c_72 c_75
private def t_77 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨124,0⟩ ⟨0,0⟩ ⟨51,-118⟩ 5) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-125⟩ 3)) (.splitX3 (.leaf ⟨48,113⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨25,-59⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-125⟩ 3)) (.splitX3 (.leaf ⟨31,124⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 3))))
private theorem c_77 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (737280) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 3) (.splitY3 (.leaf ⟨7,29⟩ ⟨0,0⟩ ⟨48,2⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨18,-127⟩ 3) (.splitY3 (.leaf ⟨21,87⟩ ⟨0,0⟩ ⟨144,4⟩ 4) (.leaf ⟨16,35⟩ ⟨1,0⟩ ⟨218,24⟩ 6))))
private theorem c_78 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (557056) (770048) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨8,83⟩ ⟨0,0⟩ ⟨130,16⟩ 3) (.leaf ⟨8,77⟩ ⟨0,0⟩ ⟨136,4⟩ 4)) (.splitY3 (.leaf ⟨17,24⟩ ⟨1,0⟩ ⟨192,-20⟩ 7) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 3) (.leaf ⟨7,19⟩ ⟨1,0⟩ ⟨176,32⟩ 6))))
private theorem c_79 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (557056) (770048) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨18,89⟩ ⟨0,0⟩ ⟨144,2⟩ 3) (.leaf ⟨10,65⟩ ⟨0,0⟩ ⟨118,2⟩ 5)) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨26,-125⟩ 2) (.splitY2 (.splitX2 (.leaf ⟨4,15⟩ ⟨0,0⟩ ⟨32,0⟩ 5) (.leaf ⟨4,15⟩ ⟨0,0⟩ ⟨32,0⟩ 5)) (.leaf ⟨16,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_80 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (557056) (770048) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitX2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (557056) (770048) (32768) (16384) t_81 = true := combine_splitX2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := .splitY2 t_78 t_81
private theorem c_82 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (770048) (32768) (16384) t_82 = true := combine_splitY2 (by decide) c_78 c_81
private def t_83 : TwoVarTree := .splitY3 t_77 t_82
private theorem c_83 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (557056) (753664) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_77 c_82
private def t_84 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨17,-62⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨18,71⟩ ⟨0,0⟩ ⟨128,16⟩ 3) (.leaf ⟨22,57⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY2 (.leaf ⟨23,59⟩ ⟨0,0⟩ ⟨128,-4⟩ 5) (.leaf ⟨7,60⟩ ⟨0,0⟩ ⟨128,24⟩ 6)))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 4) (.splitY3 (.leaf ⟨48,7⟩ ⟨0,0⟩ ⟨45,-76⟩ 4) (.splitY2 .skip (.leaf ⟨16,38⟩ ⟨1,0⟩ ⟨218,52⟩ 4)))))
private theorem c_84 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (622592) (737280) (32768) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨20,73⟩ ⟨0,0⟩ ⟨132,4⟩ 4) (.splitY2 (.leaf ⟨16,26⟩ ⟨1,0⟩ ⟨192,8⟩ 8) (.leaf ⟨16,22⟩ ⟨1,0⟩ ⟨196,0⟩ 6))) (.splitY3 (.leaf ⟨11,29⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨19,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_85 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (622592) (737280) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨22,73⟩ ⟨0,0⟩ ⟨136,4⟩ 4) (.splitY2 (.leaf ⟨15,34⟩ ⟨1,0⟩ ⟨212,44⟩ 8) (.leaf ⟨29,57⟩ ⟨0,0⟩ ⟨128,-24⟩ 4))) (.splitY3 (.leaf ⟨21,58⟩ ⟨0,0⟩ ⟨128,4⟩ 5) (.leaf ⟨20,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))
private theorem c_86 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (622592) (737280) (32768) (16384) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitX2 t_85 t_86
private theorem c_87 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (622592) (737280) (32768) (16384) t_87 = true := combine_splitX2 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitY2 t_84 t_87
private theorem c_88 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (737280) (32768) (16384) t_88 = true := combine_splitY2 (by decide) c_84 c_87
private def t_89 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨16,27⟩ ⟨1,0⟩ ⟨188,8⟩ 4) (.leaf ⟨15,27⟩ ⟨1,0⟩ ⟨184,32⟩ 6)) (.splitX2 (.leaf ⟨16,23⟩ ⟨1,0⟩ ⟨194,6⟩ 4) (.leaf ⟨16,27⟩ ⟨1,0⟩ ⟨206,20⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨15,25⟩ ⟨1,0⟩ ⟨206,12⟩ 4) (.leaf ⟨11,31⟩ ⟨1,0⟩ ⟨216,36⟩ 4)) (.leaf ⟨16,23⟩ ⟨1,0⟩ ⟨218,4⟩ 5)))
private theorem c_89 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (606208) (770048) (16384) (16384) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitY3 (.leaf ⟨8,31⟩ ⟨0,0⟩ ⟨64,0⟩ 5) (.leaf ⟨16,23⟩ ⟨1,0⟩ ⟨218,14⟩ 5))
private theorem c_90 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (638976) (770048) (16384) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitX3 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-884736) (425984) (32768) (32768) (622592) (770048) (32768) (16384) t_91 = true := combine_splitX3 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨15,34⟩ ⟨1,0⟩ ⟨218,48⟩ 7)) .skip) .skip)
private theorem c_92 : checkTwoVarTree true (-819200) (425984) (32768) (32768) (622592) (770048) (32768) (16384) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX2 t_91 t_92
private theorem c_93 : checkTwoVarTree true (-851968) (425984) (65536) (32768) (622592) (770048) (32768) (16384) t_93 = true := combine_splitX2 (by decide) c_91 c_92
private def t_94 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨13,29⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.leaf ⟨23,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨8,25⟩ ⟨1,0⟩ ⟨200,52⟩ 6) (.leaf ⟨8,19⟩ ⟨1,0⟩ ⟨192,56⟩ 6)) (.splitY2 (.leaf ⟨8,21⟩ ⟨1,0⟩ ⟨212,56⟩ 5) (.leafQ3 6))))
private theorem c_94 : checkTwoVarTree true (-884736) (491520) (32768) (32768) (622592) (770048) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨27,58⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitY2 (.leaf ⟨6,15⟩ ⟨0,0⟩ ⟨32,0⟩ 4) (.leaf ⟨15,20⟩ ⟨1,0⟩ ⟨218,16⟩ 3))) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨19,30⟩ ⟨1,0⟩ ⟨218,6⟩ 2) .skip) .skip) (.leaf ⟨9,26⟩ ⟨1,0⟩ ⟨218,72⟩ 4)) (.splitY2 .skip (.splitX2 (.leafQ3 3) .skip))))
private theorem c_95 : checkTwoVarTree true (-819200) (491520) (32768) (32768) (622592) (770048) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := .splitX2 t_94 t_95
private theorem c_96 : checkTwoVarTree true (-851968) (491520) (65536) (32768) (622592) (770048) (32768) (16384) t_96 = true := combine_splitX2 (by decide) c_94 c_95
private def t_97 : TwoVarTree := .splitY2 t_93 t_96
private theorem c_97 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (770048) (32768) (16384) t_97 = true := combine_splitY2 (by decide) c_93 c_96
private def t_98 : TwoVarTree := .splitY3 t_88 t_97
private theorem c_98 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (622592) (753664) (32768) (32768) t_98 = true := combine_splitY3 (by decide) c_88 c_97
private def t_99 : TwoVarTree := .splitX3 t_83 t_98
private theorem c_99 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (589824) (753664) (65536) (32768) t_99 = true := combine_splitX3 (by decide) c_83 c_98
private def t_100 : TwoVarTree := .splitY3 t_76 t_99
private theorem c_100 : checkTwoVarTree true (-851968) (458752) (65536) (65536) (589824) (720896) (65536) (65536) t_100 = true := combine_splitY3 (by decide) c_76 c_99
private def t_101 : TwoVarTree := .splitX2 t_71 t_100
private theorem c_101 : checkTwoVarTree true (-917504) (458752) (131072) (65536) (589824) (720896) (65536) (65536) t_101 = true := combine_splitX2 (by decide) c_71 c_100
private def t_102 : TwoVarTree := .splitY2 t_46 t_101
private theorem c_102 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (589824) (720896) (65536) (65536) t_102 = true := combine_splitY2 (by decide) c_46 c_101

def s3_tree_39 : TwoVarTree := t_102
theorem s3_cert_39 : checkTwoVarTree true (-917504) (393216) (131072) (131072) (589824) (720896) (65536) (65536) s3_tree_39 = true := c_102

end DualSmale
