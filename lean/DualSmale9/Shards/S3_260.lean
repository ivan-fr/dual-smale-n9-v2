import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_0 : checkTwoVarTree true (589824) (557056) (65536) (32768) (-720896) (557056) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 .skip (.splitX3 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (557056) (622592) (32768) (32768) (-720896) (557056) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨120,2⟩ ⟨42,-81⟩ ⟨0,0⟩ 6) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨40,-79⟩ ⟨0,0⟩ 2) .skip))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_2 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-720896) (557056) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨35,-82⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨8,0⟩ ⟨2,-5⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨56,-115⟩ ⟨0,0⟩ 7) (.splitX3 .skip (.leaf ⟨128,20⟩ ⟨80,-115⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨56,0⟩ ⟨27,-58⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨9,24⟩ ⟨32,2⟩ ⟨0,0⟩ 3))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_3 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-720896) (557056) (65536) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY2 t_2 t_3
private theorem c_4 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-720896) (557056) (65536) (32768) t_4 = true := combine_splitY2 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .splitX2 t_1 t_4
private theorem c_5 : checkTwoVarTree true (589824) (622592) (65536) (32768) (-720896) (557056) (65536) (32768) t_5 = true := combine_splitX2 (by decide) c_1 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-720896) (557056) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := .skip
private theorem c_7 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-753664) (622592) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7)))))
private theorem c_8 : checkTwoVarTree true (589824) (557056) (65536) (32768) (-688128) (622592) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨128,0⟩ ⟨31,-85⟩ ⟨0,0⟩ 4) .skip))))
private theorem c_9 : checkTwoVarTree true (557056) (622592) (32768) (32768) (-688128) (622592) (32768) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨102,0⟩ ⟨44,-81⟩ ⟨0,0⟩ 5) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨59,-113⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨110,-8⟩ ⟨52,-113⟩ ⟨0,0⟩ 5)))))
private theorem c_10 : checkTwoVarTree true (622592) (606208) (32768) (16384) (-688128) (622592) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨64,0⟩ ⟨18,-41⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨51,-118⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨33,104⟩ ⟨128,20⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨57,83⟩ ⟨128,-16⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨112,8⟩ ⟨82,-131⟩ ⟨0,0⟩ 4) (.leaf ⟨47,107⟩ ⟨128,0⟩ ⟨0,0⟩ 5))))
private theorem c_11 : checkTwoVarTree true (622592) (638976) (32768) (16384) (-688128) (622592) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitY2 t_10 t_11
private theorem c_12 : checkTwoVarTree true (622592) (622592) (32768) (32768) (-688128) (622592) (32768) (32768) t_12 = true := combine_splitY2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitX2 t_9 t_12
private theorem c_13 : checkTwoVarTree true (589824) (622592) (65536) (32768) (-688128) (622592) (32768) (32768) t_13 = true := combine_splitX2 (by decide) c_9 c_12
private def t_14 : TwoVarTree := .splitY2 t_8 t_13
private theorem c_14 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-688128) (622592) (32768) (32768) t_14 = true := combine_splitY2 (by decide) c_8 c_13
private def t_15 : TwoVarTree := .splitX3 t_7 t_14
private theorem c_15 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-720896) (622592) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_7 c_14
private def t_16 : TwoVarTree := .splitY3 t_6 t_15
private theorem c_16 : checkTwoVarTree true (589824) (589824) (65536) (65536) (-720896) (589824) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_6 c_15
private def t_17 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨45,-74⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨73,-105⟩ ⟨0,0⟩ 5) (.leaf ⟨38,47⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)))
private theorem c_17 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-720896) (557056) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX3 .skip (.leaf ⟨112,8⟩ ⟨97,-121⟩ ⟨0,0⟩ 7))))) .skip) (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨49,-75⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨59,79⟩ ⟨192,0⟩ ⟨1,0⟩ 6) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))) (.leaf ⟨64,0⟩ ⟨37,-52⟩ ⟨0,0⟩ 4))))
private theorem c_18 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-720896) (622592) (65536) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (688128) (557056) (32768) (32768) (-720896) (589824) (65536) (65536) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨17,24⟩ ⟨32,0⟩ ⟨0,0⟩ 3) .skip)) (.splitY2 (.splitY3 (.leaf ⟨96,2⟩ ⟨115,-138⟩ ⟨0,0⟩ 6) (.splitX3 .skip (.leaf ⟨41,50⟩ ⟨134,-2⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨80,4⟩ ⟨106,-127⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨39,47⟩ ⟨142,-8⟩ ⟨0,0⟩ 4))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)))
private theorem c_20 : checkTwoVarTree true (753664) (540672) (32768) (16384) (-720896) (589824) (65536) (65536) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨41,78⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨80,0⟩ ⟨139,-153⟩ ⟨0,0⟩ 4)) (.leaf ⟨72,0⟩ ⟨137,-127⟩ ⟨0,0⟩ 8))
private theorem c_21 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-720896) (557056) (65536) (32768) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨32,0⟩ ⟨20,-25⟩ ⟨0,0⟩ 4) .skip) (.splitY3 (.leaf ⟨59,65⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.leaf ⟨39,50⟩ ⟨218,2⟩ ⟨1,0⟩ 3)))) (.splitY2 (.splitY3 (.leaf ⟨36,51⟩ ⟨152,0⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨72,10⟩ ⟨137,-143⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨7,9⟩ ⟨30,-2⟩ ⟨0,0⟩ 3) (.leaf ⟨31,53⟩ ⟨128,0⟩ ⟨0,0⟩ 7))))
private theorem c_22 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-753664) (622592) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitX2 (.leaf ⟨32,0⟩ ⟨20,-25⟩ ⟨0,0⟩ 2) (.leaf ⟨30,31⟩ ⟨146,-2⟩ ⟨0,0⟩ 3))
private theorem c_23 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-688128) (622592) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := .splitX3 t_22 t_23
private theorem c_24 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-720896) (622592) (65536) (32768) t_24 = true := combine_splitX3 (by decide) c_22 c_23
private def t_25 : TwoVarTree := .splitY3 t_21 t_24
private theorem c_25 : checkTwoVarTree true (753664) (573440) (32768) (16384) (-720896) (589824) (65536) (65536) t_25 = true := combine_splitY3 (by decide) c_21 c_24
private def t_26 : TwoVarTree := .splitY2 t_20 t_25
private theorem c_26 : checkTwoVarTree true (753664) (557056) (32768) (32768) (-720896) (589824) (65536) (65536) t_26 = true := combine_splitY2 (by decide) c_20 c_25
private def t_27 : TwoVarTree := .splitX2 t_19 t_26
private theorem c_27 : checkTwoVarTree true (720896) (557056) (65536) (32768) (-720896) (589824) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_19 c_26
private def t_28 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨69,-110⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.leaf ⟨47,104⟩ ⟨128,12⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨23,48⟩ ⟨64,4⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨64,-111⟩ ⟨0,0⟩ 5))) (.leaf ⟨128,0⟩ ⟨70,-107⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨69,-108⟩ ⟨0,0⟩ 3))
private theorem c_28 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-720896) (557056) (65536) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨22,35⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.splitX3 .skip (.leaf ⟨33,62⟩ ⟨128,6⟩ ⟨0,0⟩ 4)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨41,63⟩ ⟨140,-4⟩ ⟨0,0⟩ 3)))))) (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨67,-109⟩ ⟨0,0⟩ 5) (.leaf ⟨64,0⟩ ⟨33,-55⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨36,-53⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-720896) (622592) (65536) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitY3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (688128) (606208) (32768) (16384) (-720896) (589824) (65536) (65536) t_30 = true := combine_splitY3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨64,0⟩ ⟨31,-56⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨61,-113⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨68,-109⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,0⟩ ⟨65,-110⟩ ⟨0,0⟩ 2))
private theorem c_31 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-720896) (557056) (65536) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨63,-111⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨43,74⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.leaf ⟨32,79⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨16,0⟩ ⟨19,-28⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨17,42⟩ ⟨206,40⟩ ⟨1,0⟩ 3) (.leaf ⟨23,28⟩ ⟨182,-2⟩ ⟨1,-1⟩ 5)) (.leaf ⟨23,38⟩ ⟨204,34⟩ ⟨1,-1⟩ 7))))
private theorem c_32 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-753664) (606208) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨25,58⟩ ⟨140,16⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨21,28⟩ ⟨176,0⟩ ⟨1,-1⟩ 5) (.leaf ⟨20,30⟩ ⟨204,20⟩ ⟨1,-1⟩ 3)))))
private theorem c_33 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-753664) (638976) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-753664) (622592) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨64,-111⟩ ⟨0,0⟩ 2) (.leaf ⟨45,76⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨39,52⟩ ⟨128,0⟩ ⟨0,0⟩ 5))
private theorem c_35 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-688128) (622592) (32768) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-720896) (622592) (65536) (32768) t_36 = true := combine_splitX3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY3 t_31 t_36
private theorem c_37 : checkTwoVarTree true (688128) (638976) (32768) (16384) (-720896) (589824) (65536) (65536) t_37 = true := combine_splitY3 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .splitY2 t_30 t_37
private theorem c_38 : checkTwoVarTree true (688128) (622592) (32768) (32768) (-720896) (589824) (65536) (65536) t_38 = true := combine_splitY2 (by decide) c_30 c_37
private def t_39 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨36,51⟩ ⟨128,0⟩ ⟨0,0⟩ 7) (.leaf ⟨64,0⟩ ⟨133,-171⟩ ⟨0,0⟩ 3)) (.leaf ⟨16,14⟩ ⟨69,0⟩ ⟨0,0⟩ 3))
private theorem c_39 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-720896) (557056) (65536) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨36,49⟩ ⟨218,14⟩ ⟨1,0⟩ 4) (.splitX3 .skip (.leaf ⟨18,24⟩ ⟨64,-5⟩ ⟨0,0⟩ 7))) (.splitY3 (.leaf ⟨34,51⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨20,36⟩ ⟨218,34⟩ ⟨1,0⟩ 3)) (.leaf ⟨17,28⟩ ⟨82,0⟩ ⟨0,0⟩ 4))))
private theorem c_40 : checkTwoVarTree true (737280) (606208) (16384) (16384) (-753664) (622592) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨27,35⟩ ⟨132,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨26,33⟩ ⟨218,18⟩ ⟨1,0⟩ 2) (.leaf ⟨21,37⟩ ⟨200,56⟩ ⟨1,-1⟩ 5))) (.splitY3 (.leaf ⟨26,33⟩ ⟨148,-14⟩ ⟨0,0⟩ 3) (.leaf ⟨25,32⟩ ⟨136,-8⟩ ⟨0,0⟩ 8)))
private theorem c_41 : checkTwoVarTree true (770048) (606208) (16384) (16384) (-753664) (622592) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-753664) (622592) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitX2 (.leaf ⟨72,0⟩ ⟨119,-158⟩ ⟨0,0⟩ 6) (.leaf ⟨15,19⟩ ⟨120,0⟩ ⟨0,0⟩ 3))
private theorem c_43 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-688128) (622592) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-720896) (622592) (65536) (32768) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY3 t_39 t_44
private theorem c_45 : checkTwoVarTree true (753664) (606208) (32768) (16384) (-720896) (589824) (65536) (65536) t_45 = true := combine_splitY3 (by decide) c_39 c_44
private def t_46 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨72,0⟩ ⟨122,-169⟩ ⟨0,0⟩ 4) (.leaf ⟨17,19⟩ ⟨120,-4⟩ ⟨0,0⟩ 2)) (.leaf ⟨23,20⟩ ⟨118,0⟩ ⟨0,0⟩ 2))
private theorem c_46 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-720896) (557056) (65536) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨19,50⟩ ⟨144,28⟩ ⟨0,0⟩ 5) (.splitX3 (.leaf ⟨20,33⟩ ⟨218,26⟩ ⟨1,0⟩ 5) (.leaf ⟨19,34⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.leaf ⟨16,35⟩ ⟨218,56⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨23,34⟩ ⟨158,-4⟩ ⟨0,0⟩ 5) (.leaf ⟨21,30⟩ ⟨218,26⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨56,0⟩ ⟨129,-168⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨86,16⟩ ⟨0,0⟩ 2)))
private theorem c_47 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-720896) (622592) (65536) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (753664) (638976) (32768) (16384) (-720896) (589824) (65536) (65536) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitY2 t_45 t_48
private theorem c_49 : checkTwoVarTree true (753664) (622592) (32768) (32768) (-720896) (589824) (65536) (65536) t_49 = true := combine_splitY2 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitX2 t_38 t_49
private theorem c_50 : checkTwoVarTree true (720896) (622592) (65536) (32768) (-720896) (589824) (65536) (65536) t_50 = true := combine_splitX2 (by decide) c_38 c_49
private def t_51 : TwoVarTree := .splitY2 t_27 t_50
private theorem c_51 : checkTwoVarTree true (720896) (589824) (65536) (65536) (-720896) (589824) (65536) (65536) t_51 = true := combine_splitY2 (by decide) c_27 c_50
private def t_52 : TwoVarTree := .splitX2 t_16 t_51
private theorem c_52 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-720896) (589824) (65536) (65536) t_52 = true := combine_splitX2 (by decide) c_16 c_51

def s3_tree_260 : TwoVarTree := t_52
theorem s3_cert_260 : checkTwoVarTree true (655360) (589824) (131072) (65536) (-720896) (589824) (65536) (65536) s3_tree_260 = true := c_52

end DualSmale
