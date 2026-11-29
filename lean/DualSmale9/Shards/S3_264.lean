import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨27,54⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip)))) .skip))
private theorem c_0 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-753664) (688128) (32768) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨11,11⟩ ⟨214,-36⟩ ⟨1,-1⟩ 2) .skip) (.leaf ⟨10,11⟩ ⟨210,-42⟩ ⟨1,-1⟩ 2))))))) .skip)
private theorem c_1 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-753664) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨13,13⟩ ⟨218,-42⟩ ⟨1,-1⟩ 3))) .skip)) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨5,9⟩ ⟨182,12⟩ ⟨1,-2⟩ 4)))) (.splitY2 (.splitX2 (.leaf ⟨10,10⟩ ⟨206,-48⟩ ⟨1,-1⟩ 4) (.splitY2 (.leaf ⟨7,10⟩ ⟨188,0⟩ ⟨1,-2⟩ 4) (.leaf ⟨5,9⟩ ⟨178,16⟩ ⟨1,-2⟩ 4))) (.leaf ⟨11,12⟩ ⟨218,-32⟩ ⟨1,-2⟩ 3))))
private theorem c_2 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-770048) (671744) (16384) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,13⟩ ⟨196,8⟩ ⟨1,-1⟩ 2)))) .skip) (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨10,16⟩ ⟨168,0⟩ ⟨1,-2⟩ 6)) (.splitY2 (.leaf ⟨7,17⟩ ⟨182,16⟩ ⟨1,-1⟩ 3) (.leaf ⟨14,15⟩ ⟨218,-28⟩ ⟨1,-1⟩ 2))) (.leaf ⟨12,14⟩ ⟨218,-16⟩ ⟨1,-1⟩ 4)))
private theorem c_3 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-737280) (671744) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.splitY2 .skip (.leaf ⟨10,13⟩ ⟨214,-8⟩ ⟨1,-2⟩ 3)) (.splitY2 (.leaf ⟨9,12⟩ ⟨206,14⟩ ⟨1,-2⟩ 4) (.leaf ⟨7,11⟩ ⟨194,32⟩ ⟨1,-2⟩ 4))) (.splitX2 (.leaf ⟨5,12⟩ ⟨198,36⟩ ⟨1,-1⟩ 3) (.leaf ⟨5,11⟩ ⟨214,56⟩ ⟨1,-1⟩ 3))) (.leaf ⟨9,11⟩ ⟨218,16⟩ ⟨1,-1⟩ 4))
private theorem c_4 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-737280) (671744) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitY2 t_3 t_4
private theorem c_5 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-737280) (671744) (16384) (16384) t_5 = true := combine_splitY2 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitX3 t_2 t_5
private theorem c_6 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-753664) (671744) (32768) (16384) t_6 = true := combine_splitX3 (by decide) c_2 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,13⟩ ⟨218,26⟩ ⟨2,-3⟩ 3)))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,14⟩ ⟨202,16⟩ ⟨1,-2⟩ 4))) .skip)) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨5,9⟩ ⟨188,32⟩ ⟨1,-1⟩ 3) .skip) (.leaf ⟨5,12⟩ ⟨212,24⟩ ⟨1,-2⟩ 3)))) (.leaf ⟨11,12⟩ ⟨218,-36⟩ ⟨1,-2⟩ 6))))
private theorem c_7 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-753664) (704512) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := .splitY3 t_6 t_7
private theorem c_8 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-753664) (688128) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_6 c_7
private def t_9 : TwoVarTree := .splitX2 t_1 t_8
private theorem c_9 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-753664) (688128) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_1 c_8
private def t_10 : TwoVarTree := .splitY2 t_0 t_9
private theorem c_10 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-753664) (688128) (32768) (32768) t_10 = true := combine_splitY2 (by decide) c_0 c_9
private def t_11 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,5⟩ ⟨8,0⟩ ⟨0,0⟩ 5)))))) .skip)
private theorem c_11 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-688128) (688128) (32768) (32768) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨22,81⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨35,72⟩ ⟨128,-12⟩ ⟨0,0⟩ 8))) (.splitY2 (.splitX2 (.leaf ⟨11,38⟩ ⟨64,6⟩ ⟨0,0⟩ 6) (.leaf ⟨16,31⟩ ⟨188,22⟩ ⟨1,-1⟩ 6)) (.splitX2 (.leaf ⟨15,23⟩ ⟨154,12⟩ ⟨1,-1⟩ 3) (.leaf ⟨18,29⟩ ⟨216,20⟩ ⟨1,-1⟩ 3)))))
private theorem c_12 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-688128) (671744) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.leaf ⟨7,19⟩ ⟨32,0⟩ ⟨0,0⟩ 6) (.leaf ⟨27,63⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨12,19⟩ ⟨186,-2⟩ ⟨1,-1⟩ 3))) (.splitX2 (.leaf ⟨8,19⟩ ⟨152,32⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,23⟩ ⟨196,52⟩ ⟨1,-1⟩ 3))))
private theorem c_13 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-688128) (671744) (32768) (16384) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨13,19⟩ ⟨154,-2⟩ ⟨1,-1⟩ 5) (.leaf ⟨15,26⟩ ⟨64,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨18,27⟩ ⟨218,8⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨12,27⟩ ⟨64,0⟩ ⟨0,0⟩ 6) (.leaf ⟨9,22⟩ ⟨212,40⟩ ⟨1,-1⟩ 3)) (.leaf ⟨8,23⟩ ⟨206,84⟩ ⟨1,-1⟩ 4)))
private theorem c_14 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-688128) (671744) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := .splitX2 t_13 t_14
private theorem c_15 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-688128) (671744) (32768) (16384) t_15 = true := combine_splitX2 (by decide) c_13 c_14
private def t_16 : TwoVarTree := .splitY2 t_12 t_15
private theorem c_16 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-688128) (671744) (32768) (16384) t_16 = true := combine_splitY2 (by decide) c_12 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,17⟩ ⟨192,24⟩ ⟨1,-1⟩ 4))) .skip))) (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨15,22⟩ ⟨190,-8⟩ ⟨1,-1⟩ 6)))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨19,13⟩ ⟨194,-70⟩ ⟨1,-1⟩ 4))) (.splitY2 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨12,21⟩ ⟨204,20⟩ ⟨1,-1⟩ 3) .skip)) (.leaf ⟨31,53⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨8,15⟩ ⟨154,30⟩ ⟨1,-1⟩ 4)))))
private theorem c_17 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-688128) (704512) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY3 t_16 t_17
private theorem c_18 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-688128) (688128) (32768) (32768) t_18 = true := combine_splitY3 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitX2 t_11 t_18
private theorem c_19 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-688128) (688128) (32768) (32768) t_19 = true := combine_splitX2 (by decide) c_11 c_18
private def t_20 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.leaf ⟨10,18⟩ ⟨186,0⟩ ⟨1,-2⟩ 5) (.leaf ⟨9,14⟩ ⟨182,14⟩ ⟨1,-2⟩ 4))))) (.splitX2 (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨7,23⟩ ⟨188,10⟩ ⟨1,-2⟩ 4)) (.leaf ⟨23,82⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY2 (.splitX2 (.leaf ⟨17,39⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,22⟩ ⟨214,16⟩ ⟨1,-2⟩ 6)) (.splitX2 (.leaf ⟨10,19⟩ ⟨212,22⟩ ⟨1,-2⟩ 4) (.leaf ⟨11,15⟩ ⟨218,22⟩ ⟨1,-1⟩ 3)))))
private theorem c_20 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-688128) (671744) (32768) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY2 (.splitX3 (.splitY3 (.splitX2 .skip (.leaf ⟨12,16⟩ ⟨184,-44⟩ ⟨1,-1⟩ 3)) .skip) (.splitX2 (.leaf ⟨8,17⟩ ⟨180,-10⟩ ⟨1,-1⟩ 3) (.leaf ⟨23,58⟩ ⟨144,-18⟩ ⟨0,0⟩ 4))) (.splitX3 (.splitX2 (.leaf ⟨3,19⟩ ⟨218,76⟩ ⟨2,-1⟩ 4) (.splitY2 (.leaf ⟨4,17⟩ ⟨206,22⟩ ⟨1,-2⟩ 4) (.leaf ⟨6,12⟩ ⟨218,18⟩ ⟨1,-2⟩ 3))) (.splitX2 (.leaf ⟨8,59⟩ ⟨150,22⟩ ⟨0,0⟩ 4) (.leaf ⟨3,5⟩ ⟨86,0⟩ ⟨0,-1⟩ 4))))
private theorem c_21 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-688128) (671744) (32768) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨5,23⟩ ⟨202,4⟩ ⟨1,-2⟩ 3) (.leaf ⟨16,57⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨5,15⟩ ⟨190,38⟩ ⟨1,-1⟩ 4)) (.leaf ⟨12,7⟩ ⟨148,-78⟩ ⟨0,-1⟩ 5)) (.leaf ⟨10,13⟩ ⟨218,-12⟩ ⟨1,-1⟩ 4))
private theorem c_22 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-688128) (671744) (32768) (16384) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-688128) (671744) (32768) (16384) t_23 = true := combine_splitX2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := .splitY2 t_20 t_23
private theorem c_24 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-688128) (671744) (32768) (16384) t_24 = true := combine_splitY2 (by decide) c_20 c_23
private def t_25 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨5,13⟩ ⟨214,18⟩ ⟨1,-2⟩ 4)) (.leaf ⟨3,11⟩ ⟨174,40⟩ ⟨1,-1⟩ 4)))))
private theorem c_25 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-704512) (704512) (16384) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨10,15⟩ ⟨208,20⟩ ⟨1,-2⟩ 3) .skip) (.splitY3 (.leaf ⟨9,57⟩ ⟨144,26⟩ ⟨0,0⟩ 3) .skip)))))
private theorem c_26 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-671744) (704512) (16384) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨6,15⟩ ⟨218,26⟩ ⟨1,-2⟩ 3))) .skip) (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨3,14⟩ ⟨218,64⟩ ⟨1,-3⟩ 3) .skip)) (.splitY2 (.leaf ⟨6,14⟩ ⟨218,22⟩ ⟨1,-2⟩ 3) (.leaf ⟨3,14⟩ ⟨218,40⟩ ⟨1,-2⟩ 3))))
private theorem c_27 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-671744) (704512) (16384) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitY2 (.splitX2 (.splitY2 (.leaf ⟨13,51⟩ ⟨140,0⟩ ⟨0,-2⟩ 3) (.splitY3 (.leaf ⟨5,10⟩ ⟨108,-18⟩ ⟨0,-1⟩ 3) .skip)) (.leaf ⟨13,19⟩ ⟨152,-64⟩ ⟨0,-1⟩ 4)) (.splitX2 (.leaf ⟨9,9⟩ ⟨130,-70⟩ ⟨0,-1⟩ 3) (.leaf ⟨7,12⟩ ⟨210,16⟩ ⟨0,-3⟩ 4)))
private theorem c_28 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-671744) (704512) (16384) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-671744) (704512) (16384) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-671744) (704512) (16384) (16384) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitX3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-688128) (704512) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitY3 t_24 t_31
private theorem c_32 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-688128) (688128) (32768) (32768) t_32 = true := combine_splitY3 (by decide) c_24 c_31
private def t_33 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,17⟩ ⟨178,-14⟩ ⟨1,-1⟩ 5) (.leaf ⟨17,57⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.leaf ⟨8,21⟩ ⟨206,56⟩ ⟨1,-1⟩ 7)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨10,14⟩ ⟨202,20⟩ ⟨1,-2⟩ 5)) (.leaf ⟨17,58⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_33 : checkTwoVarTree true (606208) (729088) (16384) (8192) (-688128) (688128) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨10,18⟩ ⟨206,16⟩ ⟨1,-2⟩ 4) (.leaf ⟨8,5⟩ ⟨96,-42⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,13⟩ ⟨186,52⟩ ⟨1,-1⟩ 3)) (.leaf ⟨9,18⟩ ⟨64,-2⟩ ⟨0,0⟩ 4)) (.splitX3 (.splitX2 .skip (.leaf ⟨8,11⟩ ⟨192,-8⟩ ⟨1,-1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨10,17⟩ ⟨218,32⟩ ⟨1,-3⟩ 4) (.leaf ⟨8,5⟩ ⟨110,-48⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,21⟩ ⟨150,-8⟩ ⟨0,-2⟩ 4))))
private theorem c_34 : checkTwoVarTree true (606208) (745472) (16384) (8192) (-688128) (688128) (32768) (32768) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := .splitY2 t_33 t_34
private theorem c_35 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-688128) (688128) (32768) (32768) t_35 = true := combine_splitY2 (by decide) c_33 c_34
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨15,20⟩ ⟨218,-8⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨4,13⟩ ⟨154,38⟩ ⟨1,-1⟩ 3)) (.leaf ⟨3,14⟩ ⟨192,48⟩ ⟨1,-1⟩ 5)) (.leaf ⟨9,15⟩ ⟨218,52⟩ ⟨1,-1⟩ 4)))
private theorem c_36 : checkTwoVarTree true (638976) (729088) (16384) (8192) (-688128) (688128) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY3 (.leaf ⟨4,19⟩ ⟨204,90⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨11,12⟩ ⟨218,-18⟩ ⟨1,-1⟩ 3) (.leaf ⟨7,13⟩ ⟨218,48⟩ ⟨1,-1⟩ 2)) (.splitX2 (.leaf ⟨12,10⟩ ⟨174,-72⟩ ⟨0,-1⟩ 2) (.leaf ⟨9,8⟩ ⟨180,-30⟩ ⟨0,-1⟩ 2))))
private theorem c_37 : checkTwoVarTree true (638976) (745472) (16384) (8192) (-688128) (688128) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-688128) (688128) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := .splitX2 t_35 t_38
private theorem c_39 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-688128) (688128) (32768) (32768) t_39 = true := combine_splitX2 (by decide) c_35 c_38
private def t_40 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨6,15⟩ ⟨218,54⟩ ⟨1,-1⟩ 4) (.leaf ⟨7,11⟩ ⟨158,-2⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨5,13⟩ ⟨192,32⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨5,13⟩ ⟨192,32⟩ ⟨1,-2⟩ 3)) (.leaf ⟨5,13⟩ ⟨198,48⟩ ⟨1,-2⟩ 7)) (.splitX2 (.leaf ⟨8,18⟩ ⟨64,-7⟩ ⟨0,0⟩ 4) (.leaf ⟨10,5⟩ ⟨178,-72⟩ ⟨0,-1⟩ 3))))
private theorem c_40 : checkTwoVarTree true (606208) (761856) (16384) (8192) (-688128) (688128) (32768) (32768) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitY3 (.leaf ⟨9,14⟩ ⟨218,24⟩ ⟨1,-1⟩ 2) (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,13⟩ ⟨194,0⟩ ⟨0,-4⟩ 4) (.splitX3 .skip (.leaf ⟨7,9⟩ ⟨184,8⟩ ⟨0,-3⟩ 3))) (.leaf ⟨9,11⟩ ⟨218,4⟩ ⟨0,-4⟩ 8)) (.leaf ⟨9,13⟩ ⟨218,2⟩ ⟨1,-2⟩ 2)) (.leaf ⟨9,6⟩ ⟨194,-56⟩ ⟨0,-1⟩ 3)))
private theorem c_41 : checkTwoVarTree true (606208) (778240) (16384) (8192) (-688128) (688128) (32768) (32768) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY2 t_40 t_41
private theorem c_42 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-688128) (688128) (32768) (32768) t_42 = true := combine_splitY2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨12,9⟩ ⟨218,-52⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨10,10⟩ ⟨172,-84⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨150,0⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨0,0⟩ ⟨154,16⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨6,7⟩ ⟨212,16⟩ ⟨0,-1⟩ 2))))
private theorem c_43 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-688128) (688128) (32768) (32768) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX2 t_42 t_43
private theorem c_44 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-688128) (688128) (32768) (32768) t_44 = true := combine_splitX2 (by decide) c_42 c_43
private def t_45 : TwoVarTree := .splitY2 t_39 t_44
private theorem c_45 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-688128) (688128) (32768) (32768) t_45 = true := combine_splitY2 (by decide) c_39 c_44
private def t_46 : TwoVarTree := .splitX2 t_32 t_45
private theorem c_46 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-688128) (688128) (32768) (32768) t_46 = true := combine_splitX2 (by decide) c_32 c_45
private def t_47 : TwoVarTree := .splitY2 t_19 t_46
private theorem c_47 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-688128) (688128) (32768) (32768) t_47 = true := combine_splitY2 (by decide) c_19 c_46
private def t_48 : TwoVarTree := .splitX3 t_10 t_47
private theorem c_48 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-720896) (688128) (65536) (32768) t_48 = true := combine_splitX3 (by decide) c_10 c_47
private def t_49 : TwoVarTree := (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨3,7⟩ ⟨150,-6⟩ ⟨0,-2⟩ 3))))))) .skip)))
private theorem c_49 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-753664) (753664) (32768) (32768) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitX2 .skip (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,16⟩ ⟨208,36⟩ ⟨1,-1⟩ 3))) .skip)))) .skip))
private theorem c_50 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-688128) (753664) (32768) (32768) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,33⟩ ⟨136,-12⟩ ⟨0,-2⟩ 2))) .skip)))) .skip)
private theorem c_51 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-688128) (753664) (32768) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨10,15⟩ ⟨218,18⟩ ⟨1,-4⟩ 5))) .skip)) (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,7⟩ ⟨120,-70⟩ ⟨0,-1⟩ 3))) .skip) (.splitY2 (.leaf ⟨7,13⟩ ⟨154,18⟩ ⟨1,-2⟩ 7) (.splitX2 (.leaf ⟨10,15⟩ ⟨218,28⟩ ⟨1,-4⟩ 4) (.leaf ⟨8,13⟩ ⟨218,18⟩ ⟨1,-1⟩ 2)))))
private theorem c_52 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-688128) (737280) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨9,15⟩ ⟨218,16⟩ ⟨0,-5⟩ 4) .skip)) (.splitY2 (.splitY3 (.leaf ⟨6,9⟩ ⟨218,4⟩ ⟨0,-3⟩ 3) .skip) (.leaf ⟨7,11⟩ ⟨218,8⟩ ⟨0,-3⟩ 4)))) (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨5,12⟩ ⟨194,12⟩ ⟨0,-3⟩ 3)) .skip) (.splitY3 (.leaf ⟨4,12⟩ ⟨190,10⟩ ⟨0,-3⟩ 4) .skip))) (.splitX2 (.leaf ⟨8,25⟩ ⟨158,-16⟩ ⟨0,-2⟩ 2) (.leaf ⟨7,5⟩ ⟨164,-62⟩ ⟨0,-1⟩ 3))))
private theorem c_53 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-688128) (737280) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨11,8⟩ ⟨150,-90⟩ ⟨0,-1⟩ 3) .skip)) (.leaf ⟨5,11⟩ ⟨204,44⟩ ⟨1,-2⟩ 3)) (.leaf ⟨12,18⟩ ⟨218,0⟩ ⟨1,-4⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨5,8⟩ ⟨124,-34⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,8⟩ ⟨218,8⟩ ⟨0,-3⟩ 5)) (.leaf ⟨3,5⟩ ⟨160,0⟩ ⟨0,-1⟩ 3)))
private theorem c_54 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-688128) (737280) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-688128) (737280) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-688128) (737280) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨180,0⟩ ⟨0,-3⟩ 4))))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨9,15⟩ ⟨218,16⟩ ⟨1,-4⟩ 8)) .skip)) (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,6⟩ ⟨156,-72⟩ ⟨0,-1⟩ 3))) .skip) (.splitY2 (.splitX2 (.leaf ⟨7,11⟩ ⟨218,30⟩ ⟨1,-4⟩ 4) (.leaf ⟨3,11⟩ ⟨214,66⟩ ⟨1,-2⟩ 3)) (.leaf ⟨1,1⟩ ⟨64,0⟩ ⟨0,-1⟩ 7)))))
private theorem c_57 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-688128) (770048) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY3 t_56 t_57
private theorem c_58 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-688128) (753664) (32768) (32768) t_58 = true := combine_splitY3 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX2 t_51 t_58
private theorem c_59 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-688128) (753664) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_51 c_58
private def t_60 : TwoVarTree := .splitY2 t_50 t_59
private theorem c_60 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-688128) (753664) (32768) (32768) t_60 = true := combine_splitY2 (by decide) c_50 c_59
private def t_61 : TwoVarTree := .splitX3 t_49 t_60
private theorem c_61 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-720896) (753664) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_49 c_60
private def t_62 : TwoVarTree := .splitY3 t_48 t_61
private theorem c_62 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-720896) (720896) (65536) (65536) t_62 = true := combine_splitY3 (by decide) c_48 c_61
private def t_63 : TwoVarTree := (.splitX3 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨14,22⟩ ⟨192,16⟩ ⟨1,-1⟩ 4)) (.splitX2 (.leaf ⟨13,22⟩ ⟨204,16⟩ ⟨1,-1⟩ 5) (.leaf ⟨10,22⟩ ⟨212,44⟩ ⟨1,-1⟩ 3)))))
private theorem c_63 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-753664) (671744) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨12,19⟩ ⟨204,8⟩ ⟨1,-1⟩ 4))) (.splitX3 .skip (.splitX2 (.leaf ⟨7,15⟩ ⟨160,28⟩ ⟨1,-1⟩ 6) (.leaf ⟨9,18⟩ ⟨212,36⟩ ⟨1,-1⟩ 3)))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 4) (.leaf ⟨9,13⟩ ⟨218,22⟩ ⟨1,-1⟩ 3)) (.leaf ⟨10,18⟩ ⟨218,46⟩ ⟨1,-1⟩ 3))))
private theorem c_64 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-753664) (671744) (32768) (16384) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-753664) (671744) (32768) (16384) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitX3 .skip (.splitY2 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,16⟩ ⟨154,20⟩ ⟨1,0⟩ 2)))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨7,12⟩ ⟨146,4⟩ ⟨1,-1⟩ 3))) (.splitY2 (.splitX2 .skip (.leaf ⟨17,35⟩ ⟨128,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨13,15⟩ ⟨218,-14⟩ ⟨1,-2⟩ 4)))))
private theorem c_66 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-753664) (704512) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitY3 t_65 t_66
private theorem c_67 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-753664) (688128) (32768) (32768) t_67 = true := combine_splitY3 (by decide) c_65 c_66
private def t_68 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨19,27⟩ ⟨216,6⟩ ⟨1,-1⟩ 4)) (.leaf ⟨18,32⟩ ⟨206,34⟩ ⟨1,-1⟩ 4)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨16,24⟩ ⟨216,18⟩ ⟨1,-1⟩ 3)))) (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨22,55⟩ ⟨136,2⟩ ⟨0,0⟩ 6) (.leaf ⟨9,26⟩ ⟨184,48⟩ ⟨1,-1⟩ 3)) (.leaf ⟨15,28⟩ ⟨204,48⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨13,20⟩ ⟨186,0⟩ ⟨1,-2⟩ 5))) (.leaf ⟨23,57⟩ ⟨128,0⟩ ⟨0,0⟩ 6))))
private theorem c_68 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-688128) (688128) (32768) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨19,28⟩ ⟨218,24⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨14,53⟩ ⟨140,14⟩ ⟨0,0⟩ 5)) (.leaf ⟨9,22⟩ ⟨204,40⟩ ⟨1,-1⟩ 4)) (.leaf ⟨9,26⟩ ⟨196,72⟩ ⟨1,-1⟩ 4))) (.splitY3 (.leaf ⟨19,25⟩ ⟨218,20⟩ ⟨1,-1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨8,20⟩ ⟨190,46⟩ ⟨1,-1⟩ 5) (.leaf ⟨9,18⟩ ⟨212,60⟩ ⟨1,-1⟩ 3)) (.leaf ⟨9,22⟩ ⟨200,80⟩ ⟨1,-1⟩ 2))))
private theorem c_69 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-688128) (688128) (32768) (32768) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-688128) (688128) (32768) (32768) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,26⟩ ⟨206,50⟩ ⟨1,-1⟩ 6) (.leaf ⟨18,29⟩ ⟨216,24⟩ ⟨1,-1⟩ 2)) (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨7,21⟩ ⟨188,36⟩ ⟨1,-1⟩ 3) .skip)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 5)) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 7)))
private theorem c_71 : checkTwoVarTree true (671744) (696320) (16384) (8192) (-688128) (688128) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY3 (.leaf ⟨9,22⟩ ⟨212,72⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨5,17⟩ ⟨170,46⟩ ⟨1,-1⟩ 4) (.leaf ⟨9,17⟩ ⟨218,40⟩ ⟨1,-1⟩ 3)) (.leaf ⟨12,20⟩ ⟨218,32⟩ ⟨1,-1⟩ 2)))
private theorem c_72 : checkTwoVarTree true (671744) (712704) (16384) (8192) (-688128) (688128) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-688128) (688128) (32768) (32768) t_73 = true := combine_splitY2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.leaf ⟨14,21⟩ ⟨218,14⟩ ⟨1,-1⟩ 4)
private theorem c_74 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-688128) (688128) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-688128) (688128) (32768) (32768) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := .splitY2 t_70 t_75
private theorem c_76 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-688128) (688128) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_70 c_75
private def t_77 : TwoVarTree := .splitX3 t_67 t_76
private theorem c_77 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-720896) (688128) (65536) (32768) t_77 = true := combine_splitX3 (by decide) c_67 c_76
private def t_78 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨8,7⟩ ⟨210,-38⟩ ⟨1,0⟩ 5))))) .skip)
private theorem c_78 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-753664) (753664) (32768) (32768) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨9,15⟩ ⟨196,16⟩ ⟨1,-2⟩ 5))))) (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨10,18⟩ ⟨218,42⟩ ⟨1,-1⟩ 3)) (.leaf ⟨9,18⟩ ⟨214,44⟩ ⟨1,-1⟩ 5))))
private theorem c_79 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-688128) (737280) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.splitX2 .skip (.leaf ⟨13,20⟩ ⟨218,4⟩ ⟨1,-2⟩ 3))) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.splitY3 (.leaf ⟨5,13⟩ ⟨188,56⟩ ⟨1,-1⟩ 3) .skip))) (.splitX2 (.splitY2 (.leaf ⟨6,17⟩ ⟨200,40⟩ ⟨1,-2⟩ 4) (.leaf ⟨5,17⟩ ⟨208,62⟩ ⟨1,-1⟩ 3)) (.leaf ⟨6,14⟩ ⟨212,72⟩ ⟨1,-1⟩ 3)))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨5,12⟩ ⟨154,38⟩ ⟨1,-1⟩ 2)) (.leaf ⟨10,16⟩ ⟨218,34⟩ ⟨1,-1⟩ 2)) (.leaf ⟨13,15⟩ ⟨218,-16⟩ ⟨1,-2⟩ 2)))
private theorem c_80 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-688128) (737280) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := .splitY2 t_79 t_80
private theorem c_81 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-688128) (737280) (32768) (16384) t_81 = true := combine_splitY2 (by decide) c_79 c_80
private def t_82 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨6,14⟩ ⟨218,46⟩ ⟨1,-2⟩ 3)) (.splitX2 (.leaf ⟨13,19⟩ ⟨218,16⟩ ⟨2,-4⟩ 2) (.leaf ⟨14,19⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))))
private theorem c_82 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-688128) (770048) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-688128) (753664) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitX3 t_78 t_83
private theorem c_84 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-720896) (753664) (65536) (32768) t_84 = true := combine_splitX3 (by decide) c_78 c_83
private def t_85 : TwoVarTree := .splitY3 t_77 t_84
private theorem c_85 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-720896) (720896) (65536) (65536) t_85 = true := combine_splitY3 (by decide) c_77 c_84
private def t_86 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨10,18⟩ ⟨204,16⟩ ⟨1,-1⟩ 4)) (.leaf ⟨14,23⟩ ⟨218,34⟩ ⟨1,-1⟩ 3)) (.splitX3 .skip (.splitX2 (.splitY2 .skip (.leaf ⟨10,10⟩ ⟨198,-18⟩ ⟨1,-1⟩ 3)) (.leaf ⟨10,14⟩ ⟨218,18⟩ ⟨1,-1⟩ 3))))
private theorem c_86 : checkTwoVarTree true (737280) (663552) (16384) (8192) (-753664) (688128) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨10,12⟩ ⟨210,2⟩ ⟨1,-1⟩ 4) (.leaf ⟨10,14⟩ ⟨218,26⟩ ⟨1,-1⟩ 3)) (.leaf ⟨10,18⟩ ⟨214,70⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨12,17⟩ ⟨218,0⟩ ⟨1,0⟩ 3) (.leaf ⟨12,15⟩ ⟨218,0⟩ ⟨1,-1⟩ 3)))
private theorem c_87 : checkTwoVarTree true (737280) (679936) (16384) (8192) (-753664) (688128) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (737280) (671744) (16384) (16384) (-753664) (688128) (32768) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitY2 (.leaf ⟨10,18⟩ ⟨218,38⟩ ⟨1,-1⟩ 7) (.leaf ⟨7,14⟩ ⟨214,68⟩ ⟨1,-1⟩ 4))
private theorem c_89 : checkTwoVarTree true (770048) (671744) (16384) (16384) (-753664) (688128) (32768) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := .splitX2 t_88 t_89
private theorem c_90 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-753664) (688128) (32768) (32768) t_90 = true := combine_splitX2 (by decide) c_88 c_89
private def t_91 : TwoVarTree := (.splitX2 (.leaf ⟨13,23⟩ ⟨218,48⟩ ⟨1,-1⟩ 7) (.leaf ⟨4,5⟩ ⟨52,0⟩ ⟨0,0⟩ 3))
private theorem c_91 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-688128) (688128) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX3 t_90 t_91
private theorem c_92 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-720896) (688128) (65536) (32768) t_92 = true := combine_splitX3 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨12,15⟩ ⟨218,-36⟩ ⟨1,-1⟩ 4)) (.leaf ⟨7,9⟩ ⟨218,12⟩ ⟨1,-1⟩ 4)) (.splitX2 (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 3)) (.leaf ⟨10,18⟩ ⟨218,20⟩ ⟨1,-1⟩ 2)) (.leaf ⟨10,18⟩ ⟨218,54⟩ ⟨1,-1⟩ 3)) (.leaf ⟨13,18⟩ ⟨218,-32⟩ ⟨1,-1⟩ 4)) (.leaf ⟨12,15⟩ ⟨218,-20⟩ ⟨1,-1⟩ 3)) (.leaf ⟨7,11⟩ ⟨218,38⟩ ⟨1,-1⟩ 3)))
private theorem c_93 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-720896) (753664) (65536) (32768) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-720896) (720896) (65536) (65536) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨10,14⟩ ⟨218,16⟩ ⟨1,-1⟩ 5) (.leaf ⟨10,12⟩ ⟨218,10⟩ ⟨1,-1⟩ 2)) (.leaf ⟨7,10⟩ ⟨102,-16⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitY2 (.leaf ⟨3,5⟩ ⟨40,4⟩ ⟨0,0⟩ 3) (.leaf ⟨4,5⟩ ⟨54,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨9,10⟩ ⟨184,0⟩ ⟨0,0⟩ 2)))
private theorem c_95 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-720896) (688128) (65536) (32768) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-1⟩ 7)) .skip) (.leaf ⟨7,10⟩ ⟨218,10⟩ ⟨1,-1⟩ 2)) (.leaf ⟨7,9⟩ ⟨140,-12⟩ ⟨0,0⟩ 5))
private theorem c_96 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-753664) (753664) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,14⟩ ⟨218,14⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨0,4⟩ ⟨212,86⟩ ⟨1,-1⟩ 5) (.leaf ⟨12,21⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨158,-16⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨212,30⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,10⟩ ⟨206,-24⟩ ⟨0,-1⟩ 5))) (.leaf ⟨7,9⟩ ⟨144,-12⟩ ⟨0,0⟩ 5))
private theorem c_97 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-688128) (753664) (32768) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := .splitX3 t_96 t_97
private theorem c_98 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-720896) (753664) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_96 c_97
private def t_99 : TwoVarTree := .splitY3 t_95 t_98
private theorem c_99 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-720896) (720896) (65536) (65536) t_99 = true := combine_splitY3 (by decide) c_95 c_98
private def t_100 : TwoVarTree := .splitY2 t_94 t_99
private theorem c_100 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-720896) (720896) (65536) (65536) t_100 = true := combine_splitY2 (by decide) c_94 c_99
private def t_101 : TwoVarTree := .splitX2 t_85 t_100
private theorem c_101 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-720896) (720896) (65536) (65536) t_101 = true := combine_splitX2 (by decide) c_85 c_100
private def t_102 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 .skip (.splitY2 (.splitY3 (.leaf ⟨11,15⟩ ⟨208,0⟩ ⟨1,-2⟩ 3) .skip) (.leaf ⟨9,11⟩ ⟨202,0⟩ ⟨1,-2⟩ 4))) (.leaf ⟨9,15⟩ ⟨218,40⟩ ⟨1,-1⟩ 5)) (.splitX3 .skip (.splitX2 (.leaf ⟨7,12⟩ ⟨160,4⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨1,-2⟩ 6))))
private theorem c_102 : checkTwoVarTree true (671744) (729088) (16384) (8192) (-753664) (688128) (32768) (32768) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨8,12⟩ ⟨178,0⟩ ⟨1,-2⟩ 7) (.leaf ⟨6,12⟩ ⟨160,16⟩ ⟨1,-2⟩ 7)) (.leaf ⟨4,12⟩ ⟨188,48⟩ ⟨1,-1⟩ 3)) (.leaf ⟨7,15⟩ ⟨218,50⟩ ⟨1,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,10⟩ ⟨154,22⟩ ⟨1,-1⟩ 2)) (.leaf ⟨9,12⟩ ⟨218,0⟩ ⟨1,-1⟩ 3)))
private theorem c_103 : checkTwoVarTree true (671744) (745472) (16384) (8192) (-753664) (688128) (32768) (32768) t_103 = true := by decide +kernel
private def t_104 : TwoVarTree := .splitY2 t_102 t_103
private theorem c_104 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-753664) (688128) (32768) (32768) t_104 = true := combine_splitY2 (by decide) c_102 c_103
private def t_105 : TwoVarTree := (.leaf ⟨12,12⟩ ⟨218,-26⟩ ⟨1,-1⟩ 4)
private theorem c_105 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-753664) (688128) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-753664) (688128) (32768) (32768) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨9,19⟩ ⟨218,42⟩ ⟨1,-1⟩ 4) (.leaf ⟨8,17⟩ ⟨218,58⟩ ⟨1,0⟩ 2)) (.splitY2 (.leaf ⟨13,21⟩ ⟨144,-6⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨212,20⟩ ⟨0,-1⟩ 5)))
private theorem c_107 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-688128) (688128) (32768) (32768) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-720896) (688128) (65536) (32768) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨9,10⟩ ⟨218,-34⟩ ⟨1,-1⟩ 6) .skip)) (.splitY2 (.splitY3 (.leaf ⟨5,8⟩ ⟨218,26⟩ ⟨1,-1⟩ 4) .skip) (.leaf ⟨1,3⟩ ⟨208,60⟩ ⟨1,-1⟩ 3)))
private theorem c_109 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-753664) (753664) (32768) (32768) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨6,12⟩ ⟨182,26⟩ ⟨1,-2⟩ 3)) (.leaf ⟨4,13⟩ ⟨212,56⟩ ⟨1,-1⟩ 3)) (.leaf ⟨11,16⟩ ⟨218,10⟩ ⟨1,-2⟩ 2)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨11,11⟩ ⟨218,-32⟩ ⟨1,-2⟩ 2)))) (.leaf ⟨9,12⟩ ⟨218,-6⟩ ⟨1,-2⟩ 4))
private theorem c_110 : checkTwoVarTree true (671744) (737280) (16384) (16384) (-688128) (753664) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.leaf ⟨4,12⟩ ⟨212,80⟩ ⟨1,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨190,0⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 .skip (.leaf ⟨5,7⟩ ⟨218,0⟩ ⟨0,-3⟩ 5)) (.leaf ⟨1,6⟩ ⟨212,90⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨3,5⟩ ⟨36,-8⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨3,8⟩ ⟨212,68⟩ ⟨1,-1⟩ 2) (.leaf ⟨1,2⟩ ⟨146,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨0,-1⟩ 3))))
private theorem c_111 : checkTwoVarTree true (704512) (737280) (16384) (16384) (-688128) (753664) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitX2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-688128) (753664) (32768) (32768) t_112 = true := combine_splitX2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := .splitX3 t_109 t_112
private theorem c_113 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-720896) (753664) (65536) (32768) t_113 = true := combine_splitX3 (by decide) c_109 c_112
private def t_114 : TwoVarTree := .splitY3 t_108 t_113
private theorem c_114 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-720896) (720896) (65536) (65536) t_114 = true := combine_splitY3 (by decide) c_108 c_113
private def t_115 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨9,9⟩ ⟨218,-30⟩ ⟨1,-1⟩ 3) (.leaf ⟨4,10⟩ ⟨210,78⟩ ⟨1,-1⟩ 4)) (.leaf ⟨5,11⟩ ⟨218,76⟩ ⟨1,-1⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨7,10⟩ ⟨192,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨4,7⟩ ⟨212,28⟩ ⟨0,-1⟩ 3)) (.leaf ⟨1,13⟩ ⟨136,64⟩ ⟨0,0⟩ 3)))
private theorem c_115 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-720896) (688128) (65536) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.splitX3 .skip (.splitX2 (.leaf ⟨3,7⟩ ⟨198,42⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,2⟩ ⟨154,60⟩ ⟨1,-2⟩ 4))) .skip) (.splitY3 (.splitX3 (.leaf ⟨3,5⟩ ⟨116,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨3,5⟩ ⟨124,-8⟩ ⟨0,-1⟩ 5)) (.leaf ⟨3,5⟩ ⟨130,-16⟩ ⟨0,-1⟩ 6))) (.leaf ⟨5,3⟩ ⟨196,-56⟩ ⟨0,-1⟩ 5))
private theorem c_116 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-753664) (753664) (32768) (32768) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨4,9⟩ ⟨154,34⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨60,0⟩ ⟨0,-1⟩ 4)) (.leaf ⟨7,8⟩ ⟨212,-8⟩ ⟨0,-1⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨5,11⟩ ⟨218,54⟩ ⟨1,-4⟩ 7) (.leaf ⟨5,7⟩ ⟨218,18⟩ ⟨1,-1⟩ 2)) (.leaf ⟨5,18⟩ ⟨150,-14⟩ ⟨0,-2⟩ 3))) (.splitY3 (.leaf ⟨3,4⟩ ⟨168,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨1,1⟩ ⟨88,0⟩ ⟨0,-1⟩ 4)))
private theorem c_117 : checkTwoVarTree true (671744) (770048) (16384) (16384) (-688128) (753664) (32768) (32768) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨204,44⟩ ⟨0,-1⟩ 3))
private theorem c_118 : checkTwoVarTree true (704512) (770048) (16384) (16384) (-688128) (753664) (32768) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitX2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-688128) (753664) (32768) (32768) t_119 = true := combine_splitX2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitX3 t_116 t_119
private theorem c_120 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-720896) (753664) (65536) (32768) t_120 = true := combine_splitX3 (by decide) c_116 c_119
private def t_121 : TwoVarTree := .splitY3 t_115 t_120
private theorem c_121 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-720896) (720896) (65536) (65536) t_121 = true := combine_splitY3 (by decide) c_115 c_120
private def t_122 : TwoVarTree := .splitY2 t_114 t_121
private theorem c_122 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-720896) (720896) (65536) (65536) t_122 = true := combine_splitY2 (by decide) c_114 c_121
private def t_123 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨7,14⟩ ⟨218,54⟩ ⟨1,-1⟩ 2) (.leaf ⟨0,0⟩ ⟨166,-16⟩ ⟨0,-1⟩ 5)) (.leaf ⟨0,0⟩ ⟨212,20⟩ ⟨0,-1⟩ 6)) (.leaf ⟨8,11⟩ ⟨128,0⟩ ⟨0,0⟩ 8))
private theorem c_123 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-720896) (688128) (65536) (32768) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨4,4⟩ ⟨132,-16⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨212,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨200,48⟩ ⟨0,-1⟩ 4)) (.splitX2 (.splitY2 (.leaf ⟨0,0⟩ ⟨198,0⟩ ⟨0,-1⟩ 6) (.leaf ⟨0,0⟩ ⟨212,44⟩ ⟨0,-1⟩ 4)) (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 4)))
private theorem c_124 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-720896) (753664) (65536) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY3 t_123 t_124
private theorem c_125 : checkTwoVarTree true (753664) (737280) (32768) (16384) (-720896) (720896) (65536) (65536) t_125 = true := combine_splitY3 (by decide) c_123 c_124
private def t_126 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5) .skip) (.leaf ⟨6,3⟩ ⟨184,-64⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,56⟩ ⟨0,-1⟩ 5) .skip) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,84⟩ ⟨0,-1⟩ 4) .skip)))
private theorem c_126 : checkTwoVarTree true (753664) (770048) (32768) (16384) (-720896) (720896) (65536) (65536) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitY2 t_125 t_126
private theorem c_127 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-720896) (720896) (65536) (65536) t_127 = true := combine_splitY2 (by decide) c_125 c_126
private def t_128 : TwoVarTree := .splitX2 t_122 t_127
private theorem c_128 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-720896) (720896) (65536) (65536) t_128 = true := combine_splitX2 (by decide) c_122 c_127
private def t_129 : TwoVarTree := .splitY2 t_101 t_128
private theorem c_129 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-720896) (720896) (65536) (65536) t_129 = true := combine_splitY2 (by decide) c_101 c_128
private def t_130 : TwoVarTree := .splitX2 t_62 t_129
private theorem c_130 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-720896) (720896) (65536) (65536) t_130 = true := combine_splitX2 (by decide) c_62 c_129

def s3_tree_264 : TwoVarTree := t_130
theorem s3_cert_264 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-720896) (720896) (65536) (65536) s3_tree_264 = true := c_130

end DualSmale
