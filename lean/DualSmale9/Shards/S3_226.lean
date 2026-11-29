import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-884736) (425984) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨49,-114⟩ ⟨0,0⟩ 6)) (.splitX3 .skip (.leaf ⟨16,0⟩ ⟨7,-17⟩ ⟨0,0⟩ 7)))) (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨64,12⟩ ⟨36,-61⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.leaf ⟨18,57⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 .skip (.leaf ⟨112,2⟩ ⟨65,-136⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨40,69⟩ ⟨202,8⟩ ⟨0,1⟩ 2) (.leaf ⟨18,29⟩ ⟨136,0⟩ ⟨1,0⟩ 3))) (.leaf ⟨48,0⟩ ⟨27,-68⟩ ⟨0,0⟩ 3)))))
private theorem c_1 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-884736) (409600) (32768) (16384) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨112,-6⟩ ⟨39,-138⟩ ⟨0,0⟩ 8))) (.splitY2 (.leaf ⟨128,0⟩ ⟨46,-119⟩ ⟨0,0⟩ 3) (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 4)))))
private theorem c_2 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-884736) (442368) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitY3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-884736) (425984) (32768) (32768) t_3 = true := combine_splitY3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := .splitX2 t_0 t_3
private theorem c_4 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-884736) (425984) (32768) (32768) t_4 = true := combine_splitX2 (by decide) c_0 c_3
private def t_5 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨8,41⟩ ⟨50,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨128,0⟩ ⟨26,-125⟩ ⟨0,0⟩ 3))))
private theorem c_5 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-884736) (409600) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨16,-127⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨14,-127⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨14,23⟩ ⟨138,-8⟩ ⟨1,0⟩ 3))) (.leaf ⟨27,83⟩ ⟨128,-18⟩ ⟨0,0⟩ 5)) (.splitX3 (.splitX2 (.leaf ⟨1,54⟩ ⟨164,62⟩ ⟨0,1⟩ 4) (.leaf ⟨7,23⟩ ⟨142,16⟩ ⟨1,0⟩ 5)) (.leaf ⟨15,27⟩ ⟨204,20⟩ ⟨1,0⟩ 5))))
private theorem c_6 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-884736) (409600) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-884736) (409600) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,21⟩ ⟨152,0⟩ ⟨1,0⟩ 4)))))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨17,34⟩ ⟨152,-16⟩ ⟨1,0⟩ 4)))) (.splitX2 (.splitY2 .skip (.splitX2 (.leaf ⟨-1,77⟩ ⟨148,20⟩ ⟨0,1⟩ 5) (.leaf ⟨14,27⟩ ⟨162,-16⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨15,27⟩ ⟨154,-8⟩ ⟨1,0⟩ 6) (.leaf ⟨15,26⟩ ⟨166,0⟩ ⟨1,0⟩ 4)) (.leaf ⟨22,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))))
private theorem c_8 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-884736) (442368) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-884736) (425984) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨112,16⟩ ⟨59,-147⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨15,26⟩ ⟨140,0⟩ ⟨1,0⟩ 5) (.leaf ⟨16,24⟩ ⟨150,2⟩ ⟨1,0⟩ 4))) (.leaf ⟨17,38⟩ ⟨188,16⟩ ⟨1,0⟩ 5))) (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨20,117⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨16,38⟩ ⟨170,0⟩ ⟨1,0⟩ 4)) (.splitX2 (.leaf ⟨16,30⟩ ⟨162,0⟩ ⟨1,0⟩ 4) (.leaf ⟨16,26⟩ ⟨172,16⟩ ⟨1,0⟩ 3)))))
private theorem c_10 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-884736) (425984) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨28,69⟩ ⟨206,24⟩ ⟨0,1⟩ 3) (.leaf ⟨16,30⟩ ⟨152,8⟩ ⟨1,0⟩ 4)) (.leaf ⟨16,44⟩ ⟨218,40⟩ ⟨1,0⟩ 5)) (.splitX3 (.splitX2 .skip (.leaf ⟨19,32⟩ ⟨170,-20⟩ ⟨1,0⟩ 6)) (.leaf ⟨19,69⟩ ⟨128,12⟩ ⟨0,0⟩ 7)))
private theorem c_11 : checkTwoVarTree true (638976) (729088) (16384) (8192) (-884736) (425984) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨16,30⟩ ⟨176,4⟩ ⟨1,0⟩ 4) (.leaf ⟨17,28⟩ ⟨196,16⟩ ⟨1,0⟩ 3)) (.leaf ⟨12,36⟩ ⟨216,68⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨14,25⟩ ⟨164,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨20,28⟩ ⟨204,-20⟩ ⟨1,0⟩ 3)) (.leaf ⟨9,34⟩ ⟨202,56⟩ ⟨1,0⟩ 4)))
private theorem c_12 : checkTwoVarTree true (638976) (745472) (16384) (8192) (-884736) (425984) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-884736) (425984) (32768) (32768) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-884736) (425984) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨15,23⟩ ⟨148,-4⟩ ⟨1,0⟩ 5) (.leaf ⟨16,25⟩ ⟨170,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨15,31⟩ ⟨206,36⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨12,21⟩ ⟨150,4⟩ ⟨1,0⟩ 6)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4)))
private theorem c_15 : checkTwoVarTree true (606208) (761856) (16384) (8192) (-884736) (425984) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨9,63⟩ ⟨144,16⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨7,25⟩ ⟨162,8⟩ ⟨1,0⟩ 4) (.leaf ⟨8,23⟩ ⟨172,20⟩ ⟨1,0⟩ 3)) (.leaf ⟨12,61⟩ ⟨144,20⟩ ⟨0,0⟩ 4)))
private theorem c_16 : checkTwoVarTree true (606208) (778240) (16384) (8192) (-884736) (425984) (32768) (32768) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitY2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-884736) (425984) (32768) (32768) t_17 = true := combine_splitY2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,31⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 5) (.leaf ⟨17,30⟩ ⟨218,26⟩ ⟨1,0⟩ 2))) (.splitY3 (.leaf ⟨16,23⟩ ⟨218,32⟩ ⟨1,0⟩ 3) (.splitX3 (.leaf ⟨8,21⟩ ⟨188,48⟩ ⟨1,0⟩ 4) (.leaf ⟨11,16⟩ ⟨198,8⟩ ⟨1,-1⟩ 4))))
private theorem c_18 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-884736) (425984) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitX2 t_17 t_18
private theorem c_19 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-884736) (425984) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitY2 t_14 t_19
private theorem c_20 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-884736) (425984) (32768) (32768) t_20 = true := combine_splitY2 (by decide) c_14 c_19
private def t_21 : TwoVarTree := .splitX2 t_9 t_20
private theorem c_21 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-884736) (425984) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_9 c_20
private def t_22 : TwoVarTree := .splitY2 t_4 t_21
private theorem c_22 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-884736) (425984) (32768) (32768) t_22 = true := combine_splitY2 (by decide) c_4 c_21
private def t_23 : TwoVarTree := (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 5))
private theorem c_23 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-819200) (425984) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨108,-8⟩ ⟨23,-65⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨55,-4⟩ ⟨13,-36⟩ ⟨0,0⟩ 2))) (.leaf ⟨64,0⟩ ⟨8,-41⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨128,0⟩ ⟨22,-81⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨65,-6⟩ ⟨16,-62⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨14,61⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨40,127⟩ ⟨144,16⟩ ⟨0,0⟩ 2)))))
private theorem c_24 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-819200) (425984) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-819200) (425984) (32768) (32768) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨32,0⟩ ⟨7,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨64,0⟩ ⟨25,-59⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 7) (.leaf ⟨21,41⟩ ⟨64,0⟩ ⟨0,0⟩ 5)))
private theorem c_26 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-819200) (425984) (32768) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := .splitX2 t_25 t_26
private theorem c_27 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-819200) (425984) (32768) (32768) t_27 = true := combine_splitX2 (by decide) c_25 c_26
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨55,-8⟩ ⟨9,-50⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨64,2⟩ ⟨16,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨128,6⟩ ⟨52,-117⟩ ⟨0,0⟩ 2))) (.leaf ⟨128,0⟩ ⟨21,-126⟩ ⟨0,0⟩ 5)) (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨128,0⟩ ⟨18,-127⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨25,-126⟩ ⟨0,0⟩ 2)))
private theorem c_28 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-819200) (425984) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨20,91⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨23,45⟩ ⟨110,-16⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨11,63⟩ ⟨148,24⟩ ⟨0,0⟩ 4) (.leaf ⟨21,40⟩ ⟨144,-16⟩ ⟨0,0⟩ 3)))
private theorem c_29 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-819200) (425984) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-819200) (425984) (32768) (32768) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_27 t_30
private theorem c_31 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-819200) (425984) (32768) (32768) t_31 = true := combine_splitY2 (by decide) c_27 c_30
private def t_32 : TwoVarTree := .splitX3 t_22 t_31
private theorem c_32 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-851968) (425984) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_22 c_31
private def t_33 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨17,29⟩ ⟨152,6⟩ ⟨1,0⟩ 5)))))) .skip))
private theorem c_33 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-884736) (491520) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨12,24⟩ ⟨148,-2⟩ ⟨1,0⟩ 7)) (.splitX2 (.splitY2 .skip (.leaf ⟨11,19⟩ ⟨158,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,23⟩ ⟨170,24⟩ ⟨1,0⟩ 4)))))) .skip)
private theorem c_34 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-884736) (491520) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨19,53⟩ ⟨176,0⟩ ⟨0,1⟩ 6)))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨16,26⟩ ⟨168,-4⟩ ⟨1,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨17,29⟩ ⟨172,0⟩ ⟨1,0⟩ 7) (.leaf ⟨17,31⟩ ⟨198,10⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨16,29⟩ ⟨196,4⟩ ⟨1,0⟩ 3) (.leaf ⟨17,26⟩ ⟨218,16⟩ ⟨1,0⟩ 2)))))
private theorem c_35 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-884736) (475136) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨10,29⟩ ⟨184,12⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨15,22⟩ ⟨176,-12⟩ ⟨1,0⟩ 5) (.leaf ⟨8,23⟩ ⟨180,36⟩ ⟨1,0⟩ 4)))))
private theorem c_36 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-884736) (507904) (32768) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY3 t_35 t_36
private theorem c_37 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-884736) (491520) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨8,25⟩ ⟨160,16⟩ ⟨1,0⟩ 4) (.leaf ⟨16,24⟩ ⟨198,-4⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨9,21⟩ ⟨160,14⟩ ⟨1,0⟩ 4)))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨8,15⟩ ⟨146,16⟩ ⟨1,0⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨9,17⟩ ⟨170,12⟩ ⟨1,0⟩ 4) (.leaf ⟨8,15⟩ ⟨170,36⟩ ⟨1,0⟩ 3)))))
private theorem c_38 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-884736) (491520) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,40⟩ ⟨170,42⟩ ⟨0,1⟩ 4) (.leaf ⟨8,17⟩ ⟨162,32⟩ ⟨1,0⟩ 5)) (.leaf ⟨17,22⟩ ⟨218,10⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨8,19⟩ ⟨172,32⟩ ⟨1,0⟩ 3) (.leaf ⟨11,21⟩ ⟨214,32⟩ ⟨1,0⟩ 2))))
private theorem c_39 : checkTwoVarTree true (638976) (761856) (16384) (8192) (-884736) (491520) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨19,39⟩ ⟨138,-4⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨9,15⟩ ⟨170,10⟩ ⟨1,0⟩ 3) (.leaf ⟨6,17⟩ ⟨182,36⟩ ⟨1,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨4,23⟩ ⟨190,54⟩ ⟨1,0⟩ 2) (.leaf ⟨9,12⟩ ⟨160,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨11,14⟩ ⟨190,0⟩ ⟨1,-1⟩ 3))))
private theorem c_40 : checkTwoVarTree true (638976) (778240) (16384) (8192) (-884736) (491520) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitY2 t_39 t_40
private theorem c_41 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-884736) (491520) (32768) (32768) t_41 = true := combine_splitY2 (by decide) c_39 c_40
private def t_42 : TwoVarTree := .splitX2 t_38 t_41
private theorem c_42 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-884736) (491520) (32768) (32768) t_42 = true := combine_splitX2 (by decide) c_38 c_41
private def t_43 : TwoVarTree := .splitY2 t_37 t_42
private theorem c_43 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-884736) (491520) (32768) (32768) t_43 = true := combine_splitY2 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitX2 t_34 t_43
private theorem c_44 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-884736) (491520) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_34 c_43
private def t_45 : TwoVarTree := .splitY2 t_33 t_44
private theorem c_45 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-884736) (491520) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_33 c_44
private def t_46 : TwoVarTree := (.splitY3 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨108,-6⟩ ⟨20,-95⟩ ⟨0,0⟩ 6))) (.splitY2 (.splitX3 .skip (.leaf ⟨108,-8⟩ ⟨23,-98⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨114,0⟩ ⟨35,-124⟩ ⟨0,0⟩ 3))))) (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 5))))))
private theorem c_46 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-819200) (491520) (32768) (32768) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨120,-10⟩ ⟨31,-106⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.splitX3 .skip (.leaf ⟨128,12⟩ ⟨61,-121⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨33,104⟩ ⟨128,10⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨71,100⟩ ⟨144,-32⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨44,97⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨128,0⟩ ⟨49,-118⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨48,8⟩ ⟨39,-59⟩ ⟨0,0⟩ 5)))))
private theorem c_47 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-819200) (491520) (32768) (32768) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨112,16⟩ ⟨66,-121⟩ ⟨0,0⟩ 4)) (.leaf ⟨32,101⟩ ⟨128,6⟩ ⟨0,0⟩ 2)) (.splitX3 .skip (.leaf ⟨23,56⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨38,117⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨48,8⟩ ⟨36,-61⟩ ⟨0,0⟩ 6))))
private theorem c_48 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-819200) (491520) (32768) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨48,-119⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 .skip (.leaf ⟨17,37⟩ ⟨168,8⟩ ⟨1,0⟩ 4)) (.leaf ⟨13,79⟩ ⟨128,32⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨23,66⟩ ⟨120,8⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨16,27⟩ ⟨154,14⟩ ⟨1,0⟩ 5) (.leaf ⟨17,35⟩ ⟨198,18⟩ ⟨1,0⟩ 3)) (.leaf ⟨13,28⟩ ⟨60,0⟩ ⟨0,0⟩ 3))))
private theorem c_49 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-819200) (491520) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitX2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-819200) (491520) (32768) (32768) t_50 = true := combine_splitX2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY2 t_47 t_50
private theorem c_51 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-819200) (491520) (32768) (32768) t_51 = true := combine_splitY2 (by decide) c_47 c_50
private def t_52 : TwoVarTree := .splitX2 t_46 t_51
private theorem c_52 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-819200) (491520) (32768) (32768) t_52 = true := combine_splitX2 (by decide) c_46 c_51
private def t_53 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 .skip (.leaf ⟨35,93⟩ ⟨218,4⟩ ⟨1,1⟩ 4)) (.splitX3 .skip (.leaf ⟨20,107⟩ ⟨132,2⟩ ⟨0,0⟩ 3))) (.splitX3 .skip (.splitY2 .skip (.leaf ⟨27,115⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_53 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-819200) (491520) (32768) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨16,37⟩ ⟨152,-4⟩ ⟨1,0⟩ 4)) (.leaf ⟨20,39⟩ ⟨178,16⟩ ⟨1,0⟩ 6)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨27,-125⟩ ⟨0,0⟩ 5) (.leaf ⟨9,80⟩ ⟨124,20⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨12,28⟩ ⟨150,0⟩ ⟨1,0⟩ 5)) (.leaf ⟨32,81⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_54 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-819200) (491520) (32768) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-819200) (491520) (32768) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,116⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨15,24⟩ ⟨154,-2⟩ ⟨1,0⟩ 4)) (.leaf ⟨48,-2⟩ ⟨10,-71⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨10,-63⟩ ⟨0,0⟩ 3)))
private theorem c_56 : checkTwoVarTree true (540672) (761856) (16384) (8192) (-819200) (491520) (32768) (32768) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨14,23⟩ ⟨160,-8⟩ ⟨1,0⟩ 3) (.leaf ⟨15,23⟩ ⟨180,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨12,79⟩ ⟨144,10⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,27⟩ ⟨160,8⟩ ⟨1,0⟩ 4)) (.leaf ⟨5,45⟩ ⟨64,0⟩ ⟨0,0⟩ 3)))
private theorem c_57 : checkTwoVarTree true (540672) (778240) (16384) (8192) (-819200) (491520) (32768) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-819200) (491520) (32768) (32768) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨7,21⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨9,27⟩ ⟨160,4⟩ ⟨1,0⟩ 6) (.leaf ⟨15,25⟩ ⟨184,-10⟩ ⟨1,0⟩ 3)) (.leaf ⟨19,32⟩ ⟨218,-10⟩ ⟨1,0⟩ 3))) (.splitY3 (.splitX3 (.leaf ⟨4,15⟩ ⟨32,0⟩ ⟨0,0⟩ 5) (.leaf ⟨16,25⟩ ⟨218,10⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨15,49⟩ ⟨218,30⟩ ⟨1,1⟩ 3) (.leaf ⟨7,20⟩ ⟨208,24⟩ ⟨1,-1⟩ 6))))
private theorem c_59 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-819200) (491520) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-819200) (491520) (32768) (32768) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitY2 t_55 t_60
private theorem c_61 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-819200) (491520) (32768) (32768) t_61 = true := combine_splitY2 (by decide) c_55 c_60
private def t_62 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨37,-122⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨16,30⟩ ⟨174,2⟩ ⟨1,0⟩ 4)) (.leaf ⟨16,38⟩ ⟨210,28⟩ ⟨1,0⟩ 4))) (.splitY3 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨15,26⟩ ⟨170,0⟩ ⟨1,0⟩ 3) (.leaf ⟨16,30⟩ ⟨204,2⟩ ⟨1,0⟩ 3)) (.leaf ⟨29,65⟩ ⟨152,-4⟩ ⟨0,0⟩ 3))))
private theorem c_62 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-819200) (491520) (32768) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨23,58⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨20,31⟩ ⟨208,-2⟩ ⟨1,0⟩ 3) (.leaf ⟨17,30⟩ ⟨218,26⟩ ⟨1,0⟩ 3)) (.leaf ⟨17,31⟩ ⟨196,16⟩ ⟨1,-1⟩ 4))) (.leaf ⟨20,61⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_63 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-819200) (491520) (32768) (32768) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX2 t_62 t_63
private theorem c_64 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-819200) (491520) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_62 c_63
private def t_65 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨7,59⟩ ⟨128,28⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨3,7⟩ ⟨16,0⟩ ⟨0,0⟩ 5) (.leaf ⟨13,17⟩ ⟨170,-4⟩ ⟨1,-1⟩ 4)) (.leaf ⟨10,19⟩ ⟨184,32⟩ ⟨1,-1⟩ 4))) (.leaf ⟨15,21⟩ ⟨218,28⟩ ⟨1,0⟩ 4)) (.splitY2 (.leaf ⟨21,40⟩ ⟨132,-8⟩ ⟨0,0⟩ 5) (.leaf ⟨4,39⟩ ⟨128,40⟩ ⟨0,0⟩ 3)))
private theorem c_65 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-819200) (491520) (32768) (32768) t_65 = true := by decide +kernel
private def t_66 : TwoVarTree := .splitY2 t_64 t_65
private theorem c_66 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-819200) (491520) (32768) (32768) t_66 = true := combine_splitY2 (by decide) c_64 c_65
private def t_67 : TwoVarTree := .splitX2 t_61 t_66
private theorem c_67 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-819200) (491520) (32768) (32768) t_67 = true := combine_splitX2 (by decide) c_61 c_66
private def t_68 : TwoVarTree := .splitY2 t_52 t_67
private theorem c_68 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-819200) (491520) (32768) (32768) t_68 = true := combine_splitY2 (by decide) c_52 c_67
private def t_69 : TwoVarTree := .splitX3 t_45 t_68
private theorem c_69 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-851968) (491520) (65536) (32768) t_69 = true := combine_splitX3 (by decide) c_45 c_68
private def t_70 : TwoVarTree := .splitY3 t_32 t_69
private theorem c_70 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-851968) (458752) (65536) (65536) t_70 = true := combine_splitY3 (by decide) c_32 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨24,99⟩ ⟨128,26⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨55,111⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨32,41⟩ ⟨164,-24⟩ ⟨1,0⟩ 6)) (.leaf ⟨25,82⟩ ⟨128,18⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨64,0⟩ ⟨27,-58⟩ ⟨0,0⟩ 2))))
private theorem c_71 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-884736) (425984) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨63,-112⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨31,33⟩ ⟨168,-20⟩ ⟨1,0⟩ 5)) (.leaf ⟨37,63⟩ ⟨128,-4⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨128,0⟩ ⟨61,-112⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨11,38⟩ ⟨64,12⟩ ⟨0,0⟩ 6) (.leaf ⟨17,36⟩ ⟨160,16⟩ ⟨1,0⟩ 4)) (.leaf ⟨21,44⟩ ⟨208,50⟩ ⟨1,0⟩ 4))))
private theorem c_72 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-884736) (425984) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-884736) (425984) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitX2 (.leaf ⟨34,83⟩ ⟨136,8⟩ ⟨0,0⟩ 5) (.leaf ⟨48,0⟩ ⟨51,-88⟩ ⟨0,0⟩ 3))
private theorem c_74 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-819200) (425984) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-851968) (425984) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨35,79⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨17,37⟩ ⟨152,16⟩ ⟨1,0⟩ 7)) (.leaf ⟨96,6⟩ ⟨88,-149⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨13,40⟩ ⟨64,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨13,71⟩ ⟨128,32⟩ ⟨0,0⟩ 6)))
private theorem c_76 : checkTwoVarTree true (671744) (696320) (16384) (8192) (-884736) (425984) (32768) (32768) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨21,35⟩ ⟨166,-4⟩ ⟨1,0⟩ 3) (.leaf ⟨19,37⟩ ⟨186,14⟩ ⟨1,0⟩ 3)) (.leaf ⟨80,-4⟩ ⟨69,-150⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨19,30⟩ ⟨160,-8⟩ ⟨1,0⟩ 3)) (.leaf ⟨18,29⟩ ⟨170,6⟩ ⟨1,0⟩ 4)) (.leaf ⟨18,37⟩ ⟨202,40⟩ ⟨1,0⟩ 4)))
private theorem c_77 : checkTwoVarTree true (671744) (712704) (16384) (8192) (-884736) (425984) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-884736) (425984) (32768) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨11,29⟩ ⟨64,8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨22,35⟩ ⟨194,0⟩ ⟨1,0⟩ 4) (.leaf ⟨19,33⟩ ⟨204,28⟩ ⟨1,0⟩ 3)) (.leaf ⟨17,40⟩ ⟨218,78⟩ ⟨1,0⟩ 3))) (.leaf ⟨23,61⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_79 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-884736) (425984) (32768) (32768) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitX2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-884736) (425984) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨56,-115⟩ ⟨0,0⟩ 4)
private theorem c_81 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-819200) (425984) (32768) (32768) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitX3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-851968) (425984) (65536) (32768) t_82 = true := combine_splitX3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := .splitY2 t_75 t_82
private theorem c_83 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-851968) (425984) (65536) (32768) t_83 = true := combine_splitY2 (by decide) c_75 c_82
private def t_84 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨19,30⟩ ⟨170,0⟩ ⟨1,0⟩ 3))))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨25,77⟩ ⟨128,20⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨12,19⟩ ⟨32,0⟩ ⟨0,0⟩ 4) (.leaf ⟨27,54⟩ ⟨120,4⟩ ⟨0,0⟩ 6)))) (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨17,34⟩ ⟨162,16⟩ ⟨1,0⟩ 5)) (.splitX2 (.splitY2 .skip (.leaf ⟨25,30⟩ ⟨206,-16⟩ ⟨1,0⟩ 3)) (.leaf ⟨18,28⟩ ⟨188,24⟩ ⟨1,0⟩ 3))))))
private theorem c_84 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-884736) (491520) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨17,38⟩ ⟨60,2⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨26,40⟩ ⟨176,8⟩ ⟨1,0⟩ 4)) (.leaf ⟨39,80⟩ ⟨144,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨96,20⟩ ⟨104,-131⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨31,80⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨23,45⟩ ⟨214,60⟩ ⟨1,0⟩ 3)))) (.splitY2 (.leaf ⟨33,50⟩ ⟨218,16⟩ ⟨1,0⟩ 7) (.leaf ⟨19,56⟩ ⟨128,26⟩ ⟨0,0⟩ 4)))
private theorem c_85 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-819200) (491520) (32768) (32768) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX3 t_84 t_85
private theorem c_86 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-851968) (491520) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_84 c_85
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨22,34⟩ ⟨168,-2⟩ ⟨1,0⟩ 5) (.leaf ⟨19,36⟩ ⟨190,16⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨17,31⟩ ⟨176,0⟩ ⟨1,0⟩ 7)))) (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,26⟩ ⟨148,16⟩ ⟨1,0⟩ 3))) (.splitX2 (.leaf ⟨18,29⟩ ⟨178,14⟩ ⟨1,0⟩ 3) (.leaf ⟨18,31⟩ ⟨206,30⟩ ⟨1,0⟩ 3))) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨17,21⟩ ⟨168,0⟩ ⟨1,0⟩ 3)) (.leaf ⟨17,29⟩ ⟨204,0⟩ ⟨1,0⟩ 3)))))
private theorem c_87 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-884736) (491520) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨19,28⟩ ⟨200,8⟩ ⟨1,0⟩ 4)) (.leaf ⟨16,33⟩ ⟨212,58⟩ ⟨1,0⟩ 8)) (.splitX3 .skip (.splitX2 (.leaf ⟨18,27⟩ ⟨198,16⟩ ⟨1,0⟩ 4) (.leaf ⟨17,27⟩ ⟨218,40⟩ ⟨1,0⟩ 2))))
private theorem c_88 : checkTwoVarTree true (704512) (696320) (16384) (8192) (-884736) (491520) (32768) (32768) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨18,25⟩ ⟨190,0⟩ ⟨1,0⟩ 4) (.leaf ⟨19,25⟩ ⟨218,10⟩ ⟨1,0⟩ 3)) (.leaf ⟨18,29⟩ ⟨218,52⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨14,23⟩ ⟨204,20⟩ ⟨1,0⟩ 3)) (.leaf ⟨14,27⟩ ⟨218,52⟩ ⟨1,0⟩ 5)))
private theorem c_89 : checkTwoVarTree true (704512) (712704) (16384) (8192) (-884736) (491520) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitY2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-884736) (491520) (32768) (32768) t_90 = true := combine_splitY2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := .splitX2 t_87 t_90
private theorem c_91 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-884736) (491520) (32768) (32768) t_91 = true := combine_splitX2 (by decide) c_87 c_90
private def t_92 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨48,-4⟩ ⟨41,-90⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨17,37⟩ ⟨190,24⟩ ⟨1,0⟩ 3) (.leaf ⟨18,29⟩ ⟨200,48⟩ ⟨1,0⟩ 3)) (.leaf ⟨26,34⟩ ⟨210,6⟩ ⟨1,-1⟩ 5))) (.leaf ⟨33,56⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨14,43⟩ ⟨214,78⟩ ⟨1,0⟩ 4))
private theorem c_92 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-819200) (491520) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := .splitX3 t_91 t_92
private theorem c_93 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-851968) (491520) (65536) (32768) t_93 = true := combine_splitX3 (by decide) c_91 c_92
private def t_94 : TwoVarTree := .splitY2 t_86 t_93
private theorem c_94 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-851968) (491520) (65536) (32768) t_94 = true := combine_splitY2 (by decide) c_86 c_93
private def t_95 : TwoVarTree := .splitY3 t_83 t_94
private theorem c_95 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-851968) (458752) (65536) (65536) t_95 = true := combine_splitY3 (by decide) c_83 c_94
private def t_96 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨80,-4⟩ ⟨85,-150⟩ ⟨0,0⟩ 3) (.leaf ⟨39,52⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨19,44⟩ ⟨206,64⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨22,35⟩ ⟨218,32⟩ ⟨1,0⟩ 5) (.leaf ⟨19,48⟩ ⟨218,82⟩ ⟨1,0⟩ 2)))) (.leaf ⟨27,34⟩ ⟨140,-12⟩ ⟨0,0⟩ 4)) (.leaf ⟨15,21⟩ ⟨106,0⟩ ⟨0,0⟩ 6))
private theorem c_96 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-851968) (425984) (65536) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨23,28⟩ ⟨174,-4⟩ ⟨1,0⟩ 3)) (.leaf ⟨24,31⟩ ⟨206,4⟩ ⟨1,0⟩ 3)) (.leaf ⟨20,40⟩ ⟨216,62⟩ ⟨1,0⟩ 4)) (.splitX3 .skip (.splitX2 (.leaf ⟨19,36⟩ ⟨204,24⟩ ⟨1,0⟩ 3) (.leaf ⟨19,32⟩ ⟨218,52⟩ ⟨1,0⟩ 3))))
private theorem c_97 : checkTwoVarTree true (737280) (663552) (16384) (8192) (-884736) (491520) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨21,28⟩ ⟨190,6⟩ ⟨1,0⟩ 3) (.leaf ⟨20,30⟩ ⟨218,28⟩ ⟨1,0⟩ 3)) (.leaf ⟨19,32⟩ ⟨218,78⟩ ⟨1,0⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨15,21⟩ ⟨212,20⟩ ⟨1,0⟩ 3)) (.leaf ⟨19,30⟩ ⟨218,42⟩ ⟨1,0⟩ 3)))
private theorem c_98 : checkTwoVarTree true (737280) (679936) (16384) (8192) (-884736) (491520) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitY2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (737280) (671744) (16384) (16384) (-884736) (491520) (32768) (32768) t_99 = true := combine_splitY2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨19,34⟩ ⟨218,56⟩ ⟨1,0⟩ 4) (.leaf ⟨20,30⟩ ⟨218,26⟩ ⟨1,0⟩ 4)) (.leaf ⟨20,28⟩ ⟨218,28⟩ ⟨1,0⟩ 3))
private theorem c_100 : checkTwoVarTree true (770048) (671744) (16384) (16384) (-884736) (491520) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-884736) (491520) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitX2 (.leaf ⟨24,35⟩ ⟨124,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨4,5⟩ ⟨30,0⟩ ⟨0,0⟩ 2))
private theorem c_102 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-819200) (491520) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitX3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-851968) (491520) (65536) (32768) t_103 = true := combine_splitX3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitY3 t_96 t_103
private theorem c_104 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-851968) (458752) (65536) (65536) t_104 = true := combine_splitY3 (by decide) c_96 c_103
private def t_105 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨19,36⟩ ⟨218,58⟩ ⟨1,0⟩ 6) (.leaf ⟨17,33⟩ ⟨218,66⟩ ⟨1,0⟩ 3)) (.leaf ⟨7,11⟩ ⟨60,-1⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4))
private theorem c_105 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-851968) (425984) (65536) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨19,29⟩ ⟨218,32⟩ ⟨1,0⟩ 5) (.leaf ⟨19,27⟩ ⟨218,8⟩ ⟨1,0⟩ 4)) (.leaf ⟨19,27⟩ ⟨218,10⟩ ⟨1,0⟩ 3)) (.splitY2 (.leaf ⟨16,25⟩ ⟨218,54⟩ ⟨1,0⟩ 3) (.leaf ⟨13,22⟩ ⟨128,-8⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨8,10⟩ ⟨59,-1⟩ ⟨0,0⟩ 3) (.leaf ⟨9,10⟩ ⟨96,-4⟩ ⟨0,0⟩ 2)))
private theorem c_106 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-851968) (491520) (65536) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY3 t_105 t_106
private theorem c_107 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-851968) (458752) (65536) (65536) t_107 = true := combine_splitY3 (by decide) c_105 c_106
private def t_108 : TwoVarTree := .splitY2 t_104 t_107
private theorem c_108 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-851968) (458752) (65536) (65536) t_108 = true := combine_splitY2 (by decide) c_104 c_107
private def t_109 : TwoVarTree := .splitX2 t_95 t_108
private theorem c_109 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-851968) (458752) (65536) (65536) t_109 = true := combine_splitX2 (by decide) c_95 c_108
private def t_110 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨30,57⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨17,30⟩ ⟨178,0⟩ ⟨1,0⟩ 4) (.leaf ⟨14,29⟩ ⟨192,20⟩ ⟨1,0⟩ 3)) (.leaf ⟨18,37⟩ ⟨218,42⟩ ⟨1,0⟩ 3))) (.splitY3 (.leaf ⟨13,33⟩ ⟨218,62⟩ ⟨1,0⟩ 5) (.splitX3 (.leaf ⟨18,22⟩ ⟨218,16⟩ ⟨1,0⟩ 7) (.leaf ⟨16,19⟩ ⟨154,0⟩ ⟨1,-1⟩ 5))))
private theorem c_110 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-884736) (425984) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 (.leaf ⟨18,29⟩ ⟨218,44⟩ ⟨1,0⟩ 5) (.leaf ⟨18,30⟩ ⟨218,34⟩ ⟨1,0⟩ 3))
private theorem c_111 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-884736) (425984) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-884736) (425984) (32768) (32768) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitX2 (.leaf ⟨19,39⟩ ⟨136,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,23⟩ ⟨128,4⟩ ⟨0,0⟩ 2))
private theorem c_113 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-819200) (425984) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX3 t_112 t_113
private theorem c_114 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-851968) (425984) (65536) (32768) t_114 = true := combine_splitX3 (by decide) c_112 c_113
private def t_115 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨24,45⟩ ⟨186,8⟩ ⟨0,1⟩ 6) (.leaf ⟨13,26⟩ ⟨178,10⟩ ⟨1,0⟩ 4)) (.leaf ⟨18,29⟩ ⟨218,26⟩ ⟨1,0⟩ 3)) (.splitX3 .skip (.splitX2 (.leaf ⟨17,22⟩ ⟨200,0⟩ ⟨1,0⟩ 4) (.leaf ⟨17,24⟩ ⟨218,12⟩ ⟨1,0⟩ 3))))
private theorem c_115 : checkTwoVarTree true (671744) (729088) (16384) (8192) (-884736) (491520) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,20⟩ ⟨180,16⟩ ⟨1,0⟩ 5) (.leaf ⟨9,26⟩ ⟨202,36⟩ ⟨1,0⟩ 3)) (.leaf ⟨17,25⟩ ⟨218,32⟩ ⟨1,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨9,20⟩ ⟨186,32⟩ ⟨1,0⟩ 3)) (.leaf ⟨16,22⟩ ⟨218,12⟩ ⟨1,0⟩ 3)))
private theorem c_116 : checkTwoVarTree true (671744) (745472) (16384) (8192) (-884736) (491520) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitY2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-884736) (491520) (32768) (32768) t_117 = true := combine_splitY2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨9,26⟩ ⟨196,48⟩ ⟨1,0⟩ 6) (.leaf ⟨16,17⟩ ⟨190,0⟩ ⟨1,-1⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 4) (.leaf ⟨11,18⟩ ⟨70,-6⟩ ⟨0,0⟩ 4))) (.splitY3 (.leaf ⟨9,22⟩ ⟨218,82⟩ ⟨1,0⟩ 5) (.splitX3 (.leaf ⟨9,18⟩ ⟨218,64⟩ ⟨1,0⟩ 4) (.leaf ⟨10,25⟩ ⟨218,66⟩ ⟨1,0⟩ 2))))
private theorem c_118 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-884736) (491520) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-884736) (491520) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨19,36⟩ ⟨218,36⟩ ⟨1,0⟩ 3) (.leaf ⟨9,19⟩ ⟨68,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,22⟩ ⟨108,0⟩ ⟨0,0⟩ 3))
private theorem c_120 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-819200) (491520) (32768) (32768) t_120 = true := by decide +kernel
private def t_121 : TwoVarTree := .splitX3 t_119 t_120
private theorem c_121 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-851968) (491520) (65536) (32768) t_121 = true := combine_splitX3 (by decide) c_119 c_120
private def t_122 : TwoVarTree := .splitY3 t_114 t_121
private theorem c_122 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-851968) (458752) (65536) (65536) t_122 = true := combine_splitY3 (by decide) c_114 c_121
private def t_123 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨17,24⟩ ⟨218,26⟩ ⟨1,0⟩ 6) (.leaf ⟨11,23⟩ ⟨112,-8⟩ ⟨0,0⟩ 4)) (.leaf ⟨7,11⟩ ⟨80,0⟩ ⟨0,0⟩ 4))
private theorem c_123 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-851968) (425984) (65536) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨15,21⟩ ⟨218,12⟩ ⟨1,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,0⟩ 3) (.leaf ⟨5,13⟩ ⟨48,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨13,40⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨7,18⟩ ⟨218,66⟩ ⟨1,0⟩ 4))) (.leaf ⟨11,22⟩ ⟨218,40⟩ ⟨1,0⟩ 3)) (.splitX2 (.leaf ⟨13,22⟩ ⟨120,0⟩ ⟨0,0⟩ 4) (.leaf ⟨8,11⟩ ⟨92,-8⟩ ⟨0,0⟩ 2)))
private theorem c_124 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-851968) (491520) (65536) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY3 t_123 t_124
private theorem c_125 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-851968) (458752) (65536) (65536) t_125 = true := combine_splitY3 (by decide) c_123 c_124
private def t_126 : TwoVarTree := .splitY2 t_122 t_125
private theorem c_126 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-851968) (458752) (65536) (65536) t_126 = true := combine_splitY2 (by decide) c_122 c_125
private def t_127 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨15,21⟩ ⟨118,0⟩ ⟨0,0⟩ 3) (.leaf ⟨8,11⟩ ⟨92,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨9,24⟩ ⟨218,82⟩ ⟨1,0⟩ 3) (.leaf ⟨14,21⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨4,5⟩ ⟨45,-2⟩ ⟨0,0⟩ 3)) (.leaf ⟨8,11⟩ ⟨120,-4⟩ ⟨0,0⟩ 4)))
private theorem c_127 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-851968) (458752) (65536) (65536) t_127 = true := by decide +kernel
private def t_128 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨7,12⟩ ⟨122,8⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 (.leaf ⟨6,11⟩ ⟨82,0⟩ ⟨0,0⟩ 3) .skip) (.leaf ⟨4,15⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_128 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-851968) (458752) (65536) (65536) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := .splitY2 t_127 t_128
private theorem c_129 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-851968) (458752) (65536) (65536) t_129 = true := combine_splitY2 (by decide) c_127 c_128
private def t_130 : TwoVarTree := .splitX2 t_126 t_129
private theorem c_130 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-851968) (458752) (65536) (65536) t_130 = true := combine_splitX2 (by decide) c_126 c_129
private def t_131 : TwoVarTree := .splitY2 t_109 t_130
private theorem c_131 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-851968) (458752) (65536) (65536) t_131 = true := combine_splitY2 (by decide) c_109 c_130
private def t_132 : TwoVarTree := .splitX2 t_70 t_131
private theorem c_132 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-851968) (458752) (65536) (65536) t_132 = true := combine_splitX2 (by decide) c_70 c_131

def s3_tree_226 : TwoVarTree := t_132
theorem s3_cert_226 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-851968) (458752) (65536) (65536) s3_tree_226 = true := c_132

end DualSmale
