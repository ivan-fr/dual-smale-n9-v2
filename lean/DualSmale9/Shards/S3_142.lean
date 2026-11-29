import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (589824) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.leaf ⟨176,4⟩ ⟨-2,0⟩ ⟨7,-12⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6))
private theorem c_1 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨110,0⟩ ⟨0,0⟩ ⟨65,-114⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨48,-119⟩ 2)) (.splitX3 (.leaf ⟨104,-16⟩ ⟨0,0⟩ ⟨45,-120⟩ 4) (.leaf ⟨23,85⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨25,50⟩ ⟨0,0⟩ ⟨74,0⟩ 3) (.leaf ⟨96,-2⟩ ⟨0,0⟩ ⟨63,-150⟩ 8))) .skip) (.splitX3 (.leaf ⟨28,-5⟩ ⟨0,0⟩ ⟨11,-38⟩ 6) (.leaf ⟨49,78⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_2 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (671744) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨19,-61⟩ 2) (.splitY3 (.leaf ⟨27,30⟩ ⟨1,0⟩ ⟨214,-32⟩ 5) (.leaf ⟨25,57⟩ ⟨0,0⟩ ⟨128,-16⟩ 4))) (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨20,-61⟩ 2) (.splitY3 (.leaf ⟨8,27⟩ ⟨0,0⟩ ⟨52,8⟩ 3) (.leaf ⟨22,57⟩ ⟨0,0⟩ ⟨128,-4⟩ 4))))
private theorem c_3 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (622592) (704512) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨13,42⟩ ⟨0,0⟩ ⟨64,0⟩ 7) (.splitY3 (.leaf ⟨27,55⟩ ⟨0,0⟩ ⟨128,-12⟩ 3) (.leaf ⟨8,29⟩ ⟨0,0⟩ ⟨72,8⟩ 5))) (.splitX3 (.leaf ⟨28,85⟩ ⟨0,0⟩ ⟨128,0⟩ 5) (.splitY3 (.leaf ⟨28,55⟩ ⟨0,0⟩ ⟨132,-12⟩ 4) (.leaf ⟨13,29⟩ ⟨0,0⟩ ⟨78,-2⟩ 6))))
private theorem c_4 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (622592) (704512) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (704512) (32768) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (688128) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := .splitX3 t_1 t_6
private theorem c_7 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (589824) (688128) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_1 c_6
private def t_8 : TwoVarTree := .splitX2 t_0 t_7
private theorem c_8 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (589824) (688128) (65536) (32768) t_8 = true := combine_splitX2 (by decide) c_0 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .skip
private theorem c_10 : checkTwoVarTree true (-884736) (688128) (32768) (32768) (589824) (688128) (65536) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨53,-117⟩ 2) (.leaf ⟨5,10⟩ ⟨0,0⟩ ⟨16,0⟩ 7))) (.splitX2 .skip (.splitY3 (.leaf ⟨0,0⟩ ⟨200,4⟩ ⟨-3,6⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨-5,15⟩ 4) (.leaf ⟨40,81⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))))
private theorem c_11 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (557056) (688128) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨18,39⟩ ⟨0,0⟩ ⟨64,0⟩ 7) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨25,-59⟩ 2)) (.splitX3 (.splitY3 (.leaf ⟨11,28⟩ ⟨0,0⟩ ⟨62,-2⟩ 4) (.leaf ⟨15,59⟩ ⟨0,0⟩ ⟨144,10⟩ 6)) (.splitY3 (.leaf ⟨1,7⟩ ⟨0,0⟩ ⟨17,5⟩ 5) (.splitY2 (.splitX2 .skip (.leaf ⟨15,15⟩ ⟨1,-1⟩ ⟨218,-20⟩ 4)) (.leaf ⟨15,13⟩ ⟨1,-1⟩ ⟨218,-48⟩ 4)))))
private theorem c_12 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (622592) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitX3 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-819200) (688128) (32768) (32768) (589824) (688128) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_11 c_12
private def t_14 : TwoVarTree := .splitX2 t_10 t_13
private theorem c_14 : checkTwoVarTree true (-851968) (688128) (65536) (32768) (589824) (688128) (65536) (32768) t_14 = true := combine_splitX2 (by decide) c_10 c_13
private def t_15 : TwoVarTree := .skip
private theorem c_15 : checkTwoVarTree true (-851968) (753664) (65536) (32768) (589824) (688128) (65536) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (589824) (688128) (65536) (32768) t_16 = true := combine_splitY2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitX2 t_9 t_16
private theorem c_17 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (589824) (688128) (65536) (32768) t_17 = true := combine_splitX2 (by decide) c_9 c_16
private def t_18 : TwoVarTree := .splitY2 t_8 t_17
private theorem c_18 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (589824) (688128) (65536) (32768) t_18 = true := combine_splitY2 (by decide) c_8 c_17
private def t_19 : TwoVarTree := .skip
private theorem c_19 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (589824) (753664) (65536) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨27,125⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨27,-125⟩ 3)) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 2) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨29,-125⟩ 3)))
private theorem c_20 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (557056) (737280) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨21,-126⟩ 2)) (.leaf ⟨8,21⟩ ⟨0,0⟩ ⟨32,0⟩ 5)) .skip) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨23,-126⟩ 2) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨31,-124⟩ 2) (.leaf ⟨21,58⟩ ⟨0,0⟩ ⟨128,-20⟩ 5))))
private theorem c_21 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (557056) (737280) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitY2 t_20 t_21
private theorem c_22 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (737280) (32768) (16384) t_22 = true := combine_splitY2 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨12,75⟩ ⟨0,0⟩ ⟨136,6⟩ 4) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 3)) (.splitY3 (.leaf ⟨11,17⟩ ⟨1,0⟩ ⟨176,-4⟩ 7) (.leaf ⟨15,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨14,63⟩ ⟨0,0⟩ ⟨120,4⟩ 4) (.leaf ⟨8,59⟩ ⟨0,0⟩ ⟨120,0⟩ 7)) (.splitY3 (.leaf ⟨18,59⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.leaf ⟨16,61⟩ ⟨0,0⟩ ⟨128,0⟩ 4))))
private theorem c_23 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (557056) (770048) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨8,28⟩ ⟨1,0⟩ ⟨176,16⟩ 5) .skip) (.leaf ⟨23,59⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨17,60⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨9,14⟩ ⟨1,0⟩ ⟨188,-28⟩ 5)))
private theorem c_24 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (557056) (770048) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨9,61⟩ ⟨0,0⟩ ⟨128,4⟩ 5) (.leaf ⟨24,59⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨9,30⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.splitY2 (.leaf ⟨9,17⟩ ⟨1,0⟩ ⟨206,4⟩ 4) (.splitX2 (.leaf ⟨7,8⟩ ⟨1,-1⟩ ⟨202,-26⟩ 4) (.leaf ⟨0,0⟩ ⟨1,-2⟩ ⟨128,0⟩ 7)))))
private theorem c_25 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (557056) (770048) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitX2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (557056) (770048) (32768) (16384) t_26 = true := combine_splitX2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitY2 t_23 t_26
private theorem c_27 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (770048) (32768) (16384) t_27 = true := combine_splitY2 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitY3 t_22 t_27
private theorem c_28 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (557056) (753664) (32768) (32768) t_28 = true := combine_splitY3 (by decide) c_22 c_27
private def t_29 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨29,60⟩ ⟨0,0⟩ ⟨128,-24⟩ 4) (.leaf ⟨28,57⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨128,0⟩ 4) (.leaf ⟨11,19⟩ ⟨1,0⟩ ⟨208,28⟩ 6))) (.splitX3 (.splitY3 (.leaf ⟨7,30⟩ ⟨0,0⟩ ⟨64,0⟩ 7) (.leaf ⟨29,57⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY3 (.leaf ⟨23,59⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨12,21⟩ ⟨1,0⟩ ⟨218,52⟩ 5))))
private theorem c_29 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (622592) (737280) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨15,28⟩ ⟨0,0⟩ ⟨72,-10⟩ 7) (.splitY2 (.leaf ⟨14,29⟩ ⟨0,0⟩ ⟨64,0⟩ 3) .skip)) (.splitY3 (.leaf ⟨13,18⟩ ⟨1,0⟩ ⟨208,-4⟩ 4) (.splitY2 (.leafQ3 5) .skip)))
private theorem c_30 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (622592) (737280) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨31,56⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨17,19⟩ ⟨1,0⟩ ⟨212,-40⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨3,18⟩ ⟨0,0⟩ ⟨48,10⟩ 6) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 3))) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 6)))
private theorem c_31 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (622592) (737280) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitX2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (622592) (737280) (32768) (16384) t_32 = true := combine_splitX2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY2 t_29 t_32
private theorem c_33 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (737280) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_29 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨26,59⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨14,15⟩ ⟨1,0⟩ ⟨218,-32⟩ 4)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨8,21⟩ ⟨1,0⟩ ⟨218,52⟩ 3)) (.leafQ3 4)) (.leafQ3 5)))
private theorem c_34 : checkTwoVarTree true (-884736) (557056) (32768) (32768) (622592) (770048) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨16,24⟩ ⟨1,0⟩ ⟨218,-12⟩ 3) (.leaf ⟨15,21⟩ ⟨1,0⟩ ⟨218,-20⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨11,23⟩ ⟨1,0⟩ ⟨218,44⟩ 3) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4)) (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5)))
private theorem c_35 : checkTwoVarTree true (-819200) (557056) (32768) (32768) (622592) (770048) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (622592) (770048) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨7,8⟩ ⟨1,-1⟩ ⟨152,0⟩ 6)) .skip) (.splitY2 (.leafQ3 5) .skip)) (.splitY3 (.leafQ3 4) (.leaf ⟨10,9⟩ ⟨1,-1⟩ ⟨218,-36⟩ 4)))
private theorem c_37 : checkTwoVarTree true (-884736) (622592) (32768) (32768) (622592) (770048) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨16,12⟩ ⟨1,-1⟩ ⟨218,-68⟩ 4) (.splitY2 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 4) (.leafQ3 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨1,-1⟩ ⟨128,0⟩ 5) (.leaf ⟨11,11⟩ ⟨1,-1⟩ ⟨218,-22⟩ 3)))
private theorem c_38 : checkTwoVarTree true (-819200) (622592) (32768) (32768) (622592) (770048) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX2 t_37 t_38
private theorem c_39 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (622592) (770048) (32768) (16384) t_39 = true := combine_splitX2 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY2 t_36 t_39
private theorem c_40 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (770048) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitY3 t_33 t_40
private theorem c_41 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (622592) (753664) (32768) (32768) t_41 = true := combine_splitY3 (by decide) c_33 c_40
private def t_42 : TwoVarTree := .splitX3 t_28 t_41
private theorem c_42 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (589824) (753664) (65536) (32768) t_42 = true := combine_splitX3 (by decide) c_28 c_41
private def t_43 : TwoVarTree := .splitX2 t_19 t_42
private theorem c_43 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (589824) (753664) (65536) (32768) t_43 = true := combine_splitX2 (by decide) c_19 c_42
private def t_44 : TwoVarTree := .skip
private theorem c_44 : checkTwoVarTree true (-983040) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitX3 (.leaf ⟨19,87⟩ ⟨0,0⟩ ⟨128,0⟩ 7) (.splitY3 (.leaf ⟨23,57⟩ ⟨0,0⟩ ⟨128,-20⟩ 4) (.leaf ⟨20,59⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨13,29⟩ ⟨0,0⟩ ⟨64,0⟩ 4) (.leaf ⟨7,6⟩ ⟨1,-1⟩ ⟨154,-32⟩ 4)) (.splitY3 (.leaf ⟨11,9⟩ ⟨1,-1⟩ ⟨204,-64⟩ 7) (.splitY2 (.splitX2 .skip (.leaf ⟨3,6⟩ ⟨1,-1⟩ ⟨150,22⟩ 3)) (.leafQ3 4)))))) .skip)
private theorem c_45 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (557056) (753664) (32768) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨9,11⟩ ⟨1,-1⟩ ⟨154,-4⟩ 6) (.leaf ⟨9,9⟩ ⟨1,-1⟩ ⟨154,-16⟩ 3)) (.splitY2 (.splitX2 .skip (.leaf ⟨13,11⟩ ⟨1,-1⟩ ⟨218,-54⟩ 3)) (.leafQ3 5))) (.splitY3 (.leafQ3 7) (.leafQ3 3)))) .skip)
private theorem c_46 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (622592) (737280) (32768) (16384) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 8) (.leafQ3 3)) (.leafQ3 4))) .skip)
private theorem c_47 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (622592) (770048) (32768) (16384) t_47 = true := by decide +kernel
private def t_48 : TwoVarTree := .splitY3 t_46 t_47
private theorem c_48 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (622592) (753664) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_46 c_47
private def t_49 : TwoVarTree := .splitX3 t_45 t_48
private theorem c_49 : checkTwoVarTree true (-851968) (720896) (65536) (65536) (589824) (753664) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_45 c_48
private def t_50 : TwoVarTree := .splitX2 t_44 t_49
private theorem c_50 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (589824) (753664) (65536) (32768) t_50 = true := combine_splitX2 (by decide) c_44 c_49
private def t_51 : TwoVarTree := .splitY2 t_43 t_50
private theorem c_51 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (589824) (753664) (65536) (32768) t_51 = true := combine_splitY2 (by decide) c_43 c_50
private def t_52 : TwoVarTree := .splitY3 t_18 t_51
private theorem c_52 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (589824) (720896) (65536) (65536) t_52 = true := combine_splitY3 (by decide) c_18 c_51
private def t_53 : TwoVarTree := .skip
private theorem c_53 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (720896) (688128) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨25,37⟩ ⟨1,0⟩ ⟨206,10⟩ 5) (.leaf ⟨13,29⟩ ⟨0,0⟩ ⟨68,2⟩ 3)) (.splitY3 (.leaf ⟨19,32⟩ ⟨1,0⟩ ⟨214,44⟩ 7) (.leaf ⟨18,31⟩ ⟨1,0⟩ ⟨218,32⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨57,-115⟩ 3) (.splitY3 (.leaf ⟨13,55⟩ ⟨0,0⟩ ⟨128,36⟩ 3) (.leaf ⟨18,35⟩ ⟨1,0⟩ ⟨218,54⟩ 3))))
private theorem c_54 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (688128) (671744) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨27,56⟩ ⟨0,0⟩ ⟨136,0⟩ 3) (.leaf ⟨9,26⟩ ⟨1,0⟩ ⟨180,48⟩ 7)) (.splitY3 (.leaf ⟨19,28⟩ ⟨1,0⟩ ⟨218,16⟩ 3) (.leaf ⟨9,26⟩ ⟨1,0⟩ ⟨208,64⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨13,28⟩ ⟨0,0⟩ ⟨68,4⟩ 3) (.leaf ⟨23,43⟩ ⟨0,0⟩ ⟨120,-8⟩ 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_55 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (688128) (671744) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (671744) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨19,29⟩ ⟨1,0⟩ ⟨218,14⟩ 5) (.leaf ⟨19,24⟩ ⟨1,0⟩ ⟨218,-2⟩ 3)) (.splitY3 (.leaf ⟨19,25⟩ ⟨1,0⟩ ⟨218,10⟩ 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨18,55⟩ ⟨0,0⟩ ⟨136,20⟩ 4) (.leaf ⟨10,21⟩ ⟨0,0⟩ ⟨60,0⟩ 6)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_57 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (688128) (704512) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨21,21⟩ ⟨1,0⟩ ⟨218,-32⟩ 3) (.leafQ3 5)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨21,29⟩ ⟨1,0⟩ ⟨218,0⟩ 3) (.leaf ⟨21,18⟩ ⟨1,-1⟩ ⟨218,-42⟩ 4)) (.leafQ3 5)) (.leafQ3 3)))
private theorem c_58 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (688128) (704512) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (704512) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (688128) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_61 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (671744) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 4) (.leafQ3 4)))
private theorem c_62 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (704512) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY3 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (688128) (32768) (32768) t_63 = true := combine_splitY3 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitX3 t_60 t_63
private theorem c_64 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (720896) (688128) (65536) (32768) t_64 = true := combine_splitX3 (by decide) c_60 c_63
private def t_65 : TwoVarTree := .splitX2 t_53 t_64
private theorem c_65 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (720896) (688128) (65536) (32768) t_65 = true := combine_splitX2 (by decide) c_53 c_64
private def t_66 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨26,41⟩ ⟨0,0⟩ ⟨128,-12⟩ 4) (.leaf ⟨22,15⟩ ⟨1,-1⟩ ⟨218,-60⟩ 4)) (.leafQ3 4))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3))) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip))))
private theorem c_66 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (720896) (688128) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY2 t_65 t_66
private theorem c_67 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (720896) (688128) (65536) (32768) t_67 = true := combine_splitY2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree true (-983040) (589824) (65536) (65536) (720896) (753664) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨18,23⟩ ⟨1,0⟩ ⟨218,-6⟩ 3) (.leafQ3 3)) (.leafQ3 4)) (.leafQ3 3)) (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨19,27⟩ ⟨1,0⟩ ⟨218,12⟩ 2) (.leafQ3 3)) (.leafQ3 4)) (.leafQ3 3)))
private theorem c_69 : checkTwoVarTree true (-851968) (557056) (65536) (32768) (688128) (737280) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.leafQ3 8) (.leafQ3 3)))
private theorem c_70 : checkTwoVarTree true (-851968) (622592) (65536) (32768) (688128) (737280) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := .splitY2 t_69 t_70
private theorem c_71 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (737280) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_69 c_70
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨5,11⟩ ⟨1,0⟩ ⟨218,82⟩ 3)) (.splitX3 (.leafQ3 3) (.leaf ⟨5,15⟩ ⟨1,0⟩ ⟨218,90⟩ 3))))
private theorem c_72 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (770048) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (688128) (753664) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.leafQ3 4)))
private theorem c_74 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (753664) (753664) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX3 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-851968) (589824) (65536) (65536) (720896) (753664) (65536) (32768) t_75 = true := combine_splitX3 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitX2 t_68 t_75
private theorem c_76 : checkTwoVarTree true (-917504) (589824) (131072) (65536) (720896) (753664) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_68 c_75
private def t_77 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leaf ⟨5,9⟩ ⟨1,-1⟩ ⟨218,46⟩ 4))) .skip)) (.splitY3 (.splitY2 (.leafQ3 5) .skip) (.splitY2 (.leafQ3 3) .skip))))
private theorem c_77 : checkTwoVarTree true (-917504) (720896) (131072) (65536) (720896) (753664) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (720896) (753664) (65536) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY3 t_67 t_78
private theorem c_79 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (720896) (720896) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_67 c_78
private def t_80 : TwoVarTree := .splitX3 t_52 t_79
private theorem c_80 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (655360) (720896) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_52 c_79

def s3_tree_142 : TwoVarTree := t_80
theorem s3_cert_142 : checkTwoVarTree true (-917504) (655360) (131072) (131072) (655360) (720896) (131072) (65536) s3_tree_142 = true := c_80

end DualSmale
