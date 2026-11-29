import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitX3 (.splitX2 (.splitY3 (.splitY2 .skip (.splitX3 .skip (.leaf ⟨114,0⟩ ⟨37,-115⟩ ⟨0,0⟩ 4))) .skip) (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨112,0⟩ ⟨45,-120⟩ ⟨0,0⟩ 3)) .skip) (.splitY3 (.leaf ⟨128,0⟩ ⟨43,-121⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨18,55⟩ ⟨64,0⟩ ⟨0,0⟩ 4))))) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4))
private theorem c_0 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-589824) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 .skip (.leaf ⟨102,0⟩ ⟨37,-123⟩ ⟨0,0⟩ 4)) .skip) (.splitY3 (.splitX3 (.leaf ⟨32,0⟩ ⟨8,-31⟩ ⟨0,0⟩ 3) (.leaf ⟨96,-6⟩ ⟨29,-140⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨96,16⟩ ⟨69,-139⟩ ⟨0,0⟩ 6)))))
private theorem c_1 : checkTwoVarTree true (540672) (704512) (16384) (16384) (-622592) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨41,-121⟩ ⟨0,0⟩ 3) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨42,-121⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨8,43⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨17,81⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨16,87⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_2 : checkTwoVarTree true (573440) (704512) (16384) (16384) (-622592) (688128) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX2 t_1 t_2
private theorem c_3 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-622592) (688128) (32768) (32768) t_3 = true := combine_splitX2 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨36,-123⟩ ⟨0,0⟩ 5) (.leaf ⟨22,89⟩ ⟨128,0⟩ ⟨0,0⟩ 4))
private theorem c_4 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-557056) (688128) (32768) (32768) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-589824) (688128) (65536) (32768) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := .splitY2 t_0 t_5
private theorem c_6 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-589824) (688128) (65536) (32768) t_6 = true := combine_splitY2 (by decide) c_0 c_5
private def t_7 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨51,-118⟩ ⟨0,0⟩ 2) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨51,-117⟩ ⟨0,0⟩ 2))) (.splitY3 (.leaf ⟨38,77⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 .skip (.leaf ⟨39,73⟩ ⟨128,0⟩ ⟨0,0⟩ 4)) (.leaf ⟨19,39⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_7 : checkTwoVarTree true (606208) (671744) (16384) (16384) (-622592) (688128) (32768) (32768) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨96,0⟩ ⟨97,-171⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨20,29⟩ ⟨216,2⟩ ⟨1,-1⟩ 3)) (.leaf ⟨18,36⟩ ⟨202,22⟩ ⟨1,-1⟩ 3))) (.splitY3 (.leaf ⟨18,37⟩ ⟨200,32⟩ ⟨1,-1⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨15,7⟩ ⟨98,-54⟩ ⟨0,-1⟩ 5) (.leaf ⟨18,27⟩ ⟨218,8⟩ ⟨1,-1⟩ 2)) (.leaf ⟨17,55⟩ ⟨144,24⟩ ⟨0,0⟩ 3))))
private theorem c_8 : checkTwoVarTree true (638976) (671744) (16384) (16384) (-622592) (688128) (32768) (32768) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitX2 t_7 t_8
private theorem c_9 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-622592) (688128) (32768) (32768) t_9 = true := combine_splitX2 (by decide) c_7 c_8
private def t_10 : TwoVarTree := (.splitX2 (.leaf ⟨21,40⟩ ⟨64,0⟩ ⟨0,0⟩ 4) (.leaf ⟨15,55⟩ ⟨144,32⟩ ⟨0,0⟩ 6))
private theorem c_10 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-557056) (688128) (32768) (32768) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX3 t_9 t_10
private theorem c_11 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-589824) (688128) (65536) (32768) t_11 = true := combine_splitX3 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨17,29⟩ ⟨200,20⟩ ⟨1,-1⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨9,23⟩ ⟨158,14⟩ ⟨1,-1⟩ 5) (.leaf ⟨14,21⟩ ⟨206,12⟩ ⟨1,-1⟩ 4)) (.leaf ⟨23,55⟩ ⟨128,0⟩ ⟨0,0⟩ 5))) (.splitY3 (.leaf ⟨21,44⟩ ⟨124,-8⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨16,19⟩ ⟨208,-22⟩ ⟨1,-1⟩ 3) (.leaf ⟨14,22⟩ ⟨218,4⟩ ⟨1,-1⟩ 2)) (.leaf ⟨21,44⟩ ⟨132,-12⟩ ⟨0,0⟩ 4))))
private theorem c_12 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-622592) (688128) (32768) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.leaf ⟨18,29⟩ ⟨218,10⟩ ⟨1,-1⟩ 3) (.splitY3 (.leaf ⟨9,17⟩ ⟨168,24⟩ ⟨0,-1⟩ 5) (.leaf ⟨17,36⟩ ⟨126,0⟩ ⟨0,0⟩ 5)))
private theorem c_13 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-622592) (688128) (32768) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := .splitX2 t_12 t_13
private theorem c_14 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-622592) (688128) (32768) (32768) t_14 = true := combine_splitX2 (by decide) c_12 c_13
private def t_15 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨49,-118⟩ ⟨0,0⟩ 2) (.leaf ⟨9,26⟩ ⟨186,64⟩ ⟨0,-1⟩ 7))
private theorem c_15 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-557056) (688128) (32768) (32768) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-589824) (688128) (65536) (32768) t_16 = true := combine_splitX3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := .splitY2 t_11 t_16
private theorem c_17 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-589824) (688128) (65536) (32768) t_17 = true := combine_splitY2 (by decide) c_11 c_16
private def t_18 : TwoVarTree := .splitX2 t_6 t_17
private theorem c_18 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-589824) (688128) (65536) (32768) t_18 = true := combine_splitX2 (by decide) c_6 c_17
private def t_19 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨31,-124⟩ ⟨0,0⟩ 4) (.splitX3 .skip (.splitX2 (.leaf ⟨12,79⟩ ⟨132,10⟩ ⟨0,0⟩ 5) (.leaf ⟨17,66⟩ ⟨128,4⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨128,0⟩ ⟨29,-125⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 (.leaf ⟨25,81⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨15,21⟩ ⟨126,-56⟩ ⟨0,-1⟩ 3))) (.splitX2 (.leaf ⟨12,41⟩ ⟨152,-16⟩ ⟨0,-1⟩ 3) (.leaf ⟨8,19⟩ ⟨200,24⟩ ⟨0,-3⟩ 4)))))
private theorem c_19 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-622592) (688128) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨13,28⟩ ⟨64,-12⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨11,6⟩ ⟨88,-62⟩ ⟨0,-1⟩ 5) (.leaf ⟨27,54⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨26,57⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.leaf ⟨8,45⟩ ⟨122,16⟩ ⟨0,0⟩ 4) (.splitX3 (.splitX2 (.leaf ⟨5,14⟩ ⟨34,-2⟩ ⟨0,0⟩ 5) (.leaf ⟨11,11⟩ ⟨144,-60⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,10⟩ ⟨144,-4⟩ ⟨0,-1⟩ 5))))
private theorem c_20 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-622592) (688128) (32768) (32768) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := .splitX2 t_19 t_20
private theorem c_21 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-622592) (688128) (32768) (32768) t_21 = true := combine_splitX2 (by decide) c_19 c_20
private def t_22 : TwoVarTree := (.splitX2 (.leaf ⟨128,0⟩ ⟨33,-124⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨39,-122⟩ ⟨0,0⟩ 2))
private theorem c_22 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-557056) (688128) (32768) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitX3 t_21 t_22
private theorem c_23 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-589824) (688128) (65536) (32768) t_23 = true := combine_splitX3 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY3 (.leaf ⟨13,46⟩ ⟨120,-8⟩ ⟨0,0⟩ 7) (.splitX3 (.splitX2 (.leaf ⟨6,18⟩ ⟨216,20⟩ ⟨1,-2⟩ 4) (.leaf ⟨14,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨7,15⟩ ⟨218,40⟩ ⟨0,-3⟩ 5) (.leaf ⟨9,8⟩ ⟨154,-48⟩ ⟨0,-1⟩ 2))))
private theorem c_24 : checkTwoVarTree true (540672) (761856) (16384) (8192) (-622592) (688128) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY3 (.leaf ⟨8,19⟩ ⟨64,-8⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨6,15⟩ ⟨128,-24⟩ ⟨0,-1⟩ 3) (.leaf ⟨6,14⟩ ⟨218,38⟩ ⟨0,-3⟩ 4)) (.leaf ⟨0,0⟩ ⟨142,0⟩ ⟨0,-1⟩ 4)))
private theorem c_25 : checkTwoVarTree true (540672) (778240) (16384) (8192) (-622592) (688128) (32768) (32768) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY2 t_24 t_25
private theorem c_26 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-622592) (688128) (32768) (32768) t_26 = true := combine_splitY2 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨8,11⟩ ⟨180,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨13,19⟩ ⟨178,-64⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨144,16⟩ ⟨0,-1⟩ 4))) (.leaf ⟨3,10⟩ ⟨32,0⟩ ⟨0,0⟩ 4))
private theorem c_27 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-622592) (688128) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX2 t_26 t_27
private theorem c_28 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-622592) (688128) (32768) (32768) t_28 = true := combine_splitX2 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX2 (.leaf ⟨17,38⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.leaf ⟨8,16⟩ ⟨204,24⟩ ⟨0,-1⟩ 3))
private theorem c_29 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-557056) (688128) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-589824) (688128) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := .splitY2 t_23 t_30
private theorem c_31 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-589824) (688128) (65536) (32768) t_31 = true := combine_splitY2 (by decide) c_23 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨10,14⟩ ⟨152,0⟩ ⟨0,-1⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨12,17⟩ ⟨218,12⟩ ⟨1,-1⟩ 3) (.leaf ⟨12,17⟩ ⟨160,-40⟩ ⟨0,-1⟩ 2)) (.leaf ⟨9,11⟩ ⟨156,0⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨9,15⟩ ⟨192,20⟩ ⟨0,-1⟩ 3) (.leaf ⟨19,36⟩ ⟨140,-12⟩ ⟨0,0⟩ 7))) (.splitY2 (.leaf ⟨8,19⟩ ⟨82,4⟩ ⟨0,0⟩ 4) (.leaf ⟨9,15⟩ ⟨212,28⟩ ⟨0,-1⟩ 3)))
private theorem c_32 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-622592) (688128) (32768) (32768) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX2 (.leaf ⟨9,19⟩ ⟨184,40⟩ ⟨0,-1⟩ 3) (.leaf ⟨7,11⟩ ⟨110,0⟩ ⟨0,0⟩ 2))
private theorem c_33 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-557056) (688128) (32768) (32768) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitX3 t_32 t_33
private theorem c_34 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-589824) (688128) (65536) (32768) t_34 = true := combine_splitX3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨12,9⟩ ⟨212,-52⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨184,48⟩ ⟨0,-1⟩ 4)) (.leaf ⟨6,15⟩ ⟨212,68⟩ ⟨0,-1⟩ 3)) (.splitX2 (.leaf ⟨7,11⟩ ⟨132,0⟩ ⟨0,0⟩ 2) (.leaf ⟨10,11⟩ ⟨200,-16⟩ ⟨0,0⟩ 2)))
private theorem c_35 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-589824) (688128) (65536) (32768) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-589824) (688128) (65536) (32768) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitX2 t_31 t_36
private theorem c_37 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-589824) (688128) (65536) (32768) t_37 = true := combine_splitX2 (by decide) c_31 c_36
private def t_38 : TwoVarTree := .splitY2 t_18 t_37
private theorem c_38 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-589824) (688128) (65536) (32768) t_38 = true := combine_splitY2 (by decide) c_18 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨11,39⟩ ⟨128,-8⟩ ⟨0,-1⟩ 7))))))) .skip)
private theorem c_39 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-622592) (753664) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY2 .skip (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,22⟩ ⟨216,30⟩ ⟨1,-2⟩ 4))) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨17,24⟩ ⟨144,-50⟩ ⟨0,-1⟩ 6)) (.splitX2 (.splitY2 (.leaf ⟨7,18⟩ ⟨180,42⟩ ⟨1,-2⟩ 4) (.leaf ⟨7,15⟩ ⟨110,-18⟩ ⟨0,-1⟩ 3)) (.leaf ⟨3,2⟩ ⟨94,-16⟩ ⟨0,-1⟩ 5)))))
private theorem c_40 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-638976) (737280) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨20,25⟩ ⟨218,-14⟩ ⟨1,-1⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨13,25⟩ ⟨202,32⟩ ⟨1,-2⟩ 4) (.leaf ⟨13,22⟩ ⟨212,36⟩ ⟨1,-2⟩ 3)) (.leaf ⟨17,26⟩ ⟨80,-8⟩ ⟨0,0⟩ 3))))
private theorem c_41 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-606208) (737280) (16384) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨16,15⟩ ⟨120,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨19,54⟩ ⟨128,8⟩ ⟨0,0⟩ 3))) (.splitX2 (.leaf ⟨8,22⟩ ⟨214,36⟩ ⟨1,-2⟩ 4) (.leaf ⟨20,41⟩ ⟨120,-12⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX2 (.leaf ⟨8,55⟩ ⟨136,36⟩ ⟨0,0⟩ 4) (.leaf ⟨5,9⟩ ⟨90,4⟩ ⟨0,-1⟩ 4)) (.leaf ⟨17,36⟩ ⟨136,-4⟩ ⟨0,0⟩ 6)))
private theorem c_42 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-606208) (737280) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitY2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-606208) (737280) (16384) (16384) t_43 = true := combine_splitY2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := .splitX3 t_40 t_43
private theorem c_44 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-622592) (737280) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_40 c_43
private def t_45 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨3,20⟩ ⟨188,60⟩ ⟨1,-1⟩ 4)) (.leaf ⟨8,13⟩ ⟨154,22⟩ ⟨1,-2⟩ 3)))))
private theorem c_45 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-622592) (770048) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY3 t_44 t_45
private theorem c_46 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-622592) (753664) (32768) (32768) t_46 = true := combine_splitY3 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitX2 t_39 t_46
private theorem c_47 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-622592) (753664) (32768) (32768) t_47 = true := combine_splitX2 (by decide) c_39 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨4,31⟩ ⟨218,58⟩ ⟨3,-3⟩ 4))) (.splitX2 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨8,15⟩ ⟨154,0⟩ ⟨1,-2⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨3,28⟩ ⟨210,60⟩ ⟨2,-2⟩ 3) (.leaf ⟨11,19⟩ ⟨218,26⟩ ⟨1,-3⟩ 3)) (.splitX2 (.leaf ⟨21,56⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨15,21⟩ ⟨218,-20⟩ ⟨1,-3⟩ 2)))))
private theorem c_48 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-622592) (737280) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX3 .skip (.splitX2 (.splitY2 (.leaf ⟨6,16⟩ ⟨196,0⟩ ⟨0,-3⟩ 4) (.leaf ⟨8,17⟩ ⟨218,2⟩ ⟨0,-4⟩ 3)) (.leaf ⟨14,59⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitX2 (.leaf ⟨5,14⟩ ⟨218,26⟩ ⟨1,-3⟩ 4) (.leaf ⟨3,4⟩ ⟨90,-16⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨3,12⟩ ⟨212,76⟩ ⟨1,-2⟩ 3) (.leaf ⟨4,13⟩ ⟨218,64⟩ ⟨0,-4⟩ 4))))
private theorem c_49 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-622592) (737280) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨12,17⟩ ⟨218,-28⟩ ⟨1,-3⟩ 2) (.splitX2 (.leaf ⟨5,14⟩ ⟨204,40⟩ ⟨0,-3⟩ 4) (.leaf ⟨3,5⟩ ⟨98,16⟩ ⟨0,-1⟩ 3))) (.leaf ⟨5,24⟩ ⟨158,4⟩ ⟨0,-2⟩ 4))
private theorem c_50 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-622592) (737280) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitX2 t_49 t_50
private theorem c_51 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-622592) (737280) (32768) (16384) t_51 = true := combine_splitX2 (by decide) c_49 c_50
private def t_52 : TwoVarTree := .splitY2 t_48 t_51
private theorem c_52 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-622592) (737280) (32768) (16384) t_52 = true := combine_splitY2 (by decide) c_48 c_51
private def t_53 : TwoVarTree := (.splitX3 (.splitY2 .skip (.splitX2 .skip (.splitY3 (.splitY2 .skip (.leaf ⟨8,23⟩ ⟨142,-20⟩ ⟨0,-2⟩ 3)) .skip))) (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨11,18⟩ ⟨218,-12⟩ ⟨1,-3⟩ 2))) .skip)) (.splitX2 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨5,12⟩ ⟨218,26⟩ ⟨1,-2⟩ 2))) .skip) (.splitY2 (.leaf ⟨12,19⟩ ⟨218,12⟩ ⟨2,-5⟩ 3) (.splitX2 (.leaf ⟨3,9⟩ ⟨170,8⟩ ⟨0,-2⟩ 4) (.leaf ⟨7,13⟩ ⟨218,22⟩ ⟨1,-3⟩ 2))))))
private theorem c_53 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-622592) (770048) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := .splitY3 t_52 t_53
private theorem c_54 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-622592) (753664) (32768) (32768) t_54 = true := combine_splitY3 (by decide) c_52 c_53
private def t_55 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.splitY2 .skip (.splitY3 (.leaf ⟨4,17⟩ ⟨180,52⟩ ⟨1,-1⟩ 2) .skip)) (.leaf ⟨11,15⟩ ⟨218,-14⟩ ⟨1,-1⟩ 3)) (.splitX2 (.leaf ⟨9,11⟩ ⟨154,-4⟩ ⟨0,-2⟩ 3) (.leaf ⟨6,7⟩ ⟨118,-2⟩ ⟨0,-1⟩ 3))) (.splitX3 (.leaf ⟨10,16⟩ ⟨218,26⟩ ⟨1,-3⟩ 3) (.leaf ⟨5,7⟩ ⟨134,2⟩ ⟨0,-1⟩ 5)))
private theorem c_55 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-622592) (737280) (32768) (16384) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨9,16⟩ ⟨218,30⟩ ⟨1,-4⟩ 3))) .skip) (.splitY2 (.leaf ⟨9,19⟩ ⟨218,14⟩ ⟨1,-3⟩ 7) (.leaf ⟨9,16⟩ ⟨218,18⟩ ⟨1,-3⟩ 2)))
private theorem c_56 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-622592) (770048) (32768) (16384) t_56 = true := by decide +kernel
private def t_57 : TwoVarTree := .splitY3 t_55 t_56
private theorem c_57 : checkTwoVarTree true (606208) (737280) (16384) (16384) (-622592) (753664) (32768) (32768) t_57 = true := combine_splitY3 (by decide) c_55 c_56
private def t_58 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨11,17⟩ ⟨216,2⟩ ⟨0,-3⟩ 6) (.leaf ⟨0,0⟩ ⟨68,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨11,11⟩ ⟨212,-24⟩ ⟨0,-1⟩ 3)) (.leaf ⟨7,13⟩ ⟨154,14⟩ ⟨1,-2⟩ 5)) (.splitY3 (.leaf ⟨12,8⟩ ⟨212,-68⟩ ⟨0,-1⟩ 4) (.leaf ⟨7,13⟩ ⟨218,36⟩ ⟨1,-2⟩ 4)))
private theorem c_58 : checkTwoVarTree true (638976) (737280) (16384) (16384) (-622592) (753664) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-622592) (753664) (32768) (32768) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨10,15⟩ ⟨218,26⟩ ⟨1,-3⟩ 2) (.splitX3 (.leaf ⟨6,14⟩ ⟨218,30⟩ ⟨1,-3⟩ 4) (.leaf ⟨9,12⟩ ⟨218,22⟩ ⟨1,-3⟩ 2))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.leaf ⟨9,13⟩ ⟨218,28⟩ ⟨1,-5⟩ 3)))
private theorem c_60 : checkTwoVarTree true (606208) (770048) (16384) (16384) (-622592) (753664) (32768) (32768) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨188,16⟩ ⟨0,-1⟩ 4) (.leaf ⟨6,11⟩ ⟨150,0⟩ ⟨0,-2⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,72⟩ ⟨0,-1⟩ 3) (.leaf ⟨3,8⟩ ⟨170,28⟩ ⟨0,-1⟩ 6)))
private theorem c_61 : checkTwoVarTree true (638976) (770048) (16384) (16384) (-622592) (753664) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := .splitX2 t_60 t_61
private theorem c_62 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-622592) (753664) (32768) (32768) t_62 = true := combine_splitX2 (by decide) c_60 c_61
private def t_63 : TwoVarTree := .splitY2 t_59 t_62
private theorem c_63 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-622592) (753664) (32768) (32768) t_63 = true := combine_splitY2 (by decide) c_59 c_62
private def t_64 : TwoVarTree := .splitX2 t_54 t_63
private theorem c_64 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-622592) (753664) (32768) (32768) t_64 = true := combine_splitX2 (by decide) c_54 c_63
private def t_65 : TwoVarTree := .splitY2 t_47 t_64
private theorem c_65 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-622592) (753664) (32768) (32768) t_65 = true := combine_splitY2 (by decide) c_47 c_64
private def t_66 : TwoVarTree := (.splitX2 .skip (.splitY2 (.splitX3 .skip (.leaf ⟨46,109⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨45,-120⟩ ⟨0,0⟩ 2))))
private theorem c_66 : checkTwoVarTree true (557056) (671744) (32768) (16384) (-557056) (737280) (32768) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitX2 (.splitY2 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨37,-122⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 .skip (.leaf ⟨104,6⟩ ⟨89,-209⟩ ⟨-12,-10⟩ 3)) (.leaf ⟨31,80⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨13,32⟩ ⟨64,-4⟩ ⟨0,0⟩ 5)) (.leaf ⟨23,85⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX3 (.leaf ⟨12,26⟩ ⟨218,8⟩ ⟨1,-2⟩ 8) (.leaf ⟨7,28⟩ ⟨68,10⟩ ⟨0,0⟩ 4))))
private theorem c_67 : checkTwoVarTree true (557056) (704512) (32768) (16384) (-557056) (737280) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitY2 t_66 t_67
private theorem c_68 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-557056) (737280) (32768) (16384) t_68 = true := combine_splitY2 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨3,10⟩ ⟨16,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨10,35⟩ ⟨214,66⟩ ⟨3,-5⟩ 2) (.leaf ⟨14,57⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))))
private theorem c_69 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-557056) (770048) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitY3 t_68 t_69
private theorem c_70 : checkTwoVarTree true (557056) (688128) (32768) (32768) (-557056) (753664) (32768) (32768) t_70 = true := combine_splitY3 (by decide) c_68 c_69
private def t_71 : TwoVarTree := (.splitY2 (.splitY3 (.splitX3 (.splitX2 .skip (.leaf ⟨48,4⟩ ⟨45,-74⟩ ⟨0,0⟩ 5)) (.leaf ⟨96,12⟩ ⟨97,-148⟩ ⟨0,0⟩ 6)) .skip) (.splitY3 (.leaf ⟨39,78⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 .skip (.splitX2 .skip (.leaf ⟨27,47⟩ ⟨218,10⟩ ⟨2,-6⟩ 2)))))
private theorem c_71 : checkTwoVarTree true (606208) (671744) (16384) (16384) (-557056) (753664) (32768) (32768) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨128,0⟩ ⟨59,-113⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 .skip (.splitY2 .skip (.leaf ⟨18,29⟩ ⟨214,22⟩ ⟨1,-4⟩ 3))) (.splitX2 (.leaf ⟨17,31⟩ ⟨208,28⟩ ⟨1,-3⟩ 2) (.leaf ⟨23,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitY3 (.leaf ⟨17,39⟩ ⟨116,8⟩ ⟨0,0⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨15,25⟩ ⟨214,32⟩ ⟨1,-4⟩ 5) (.leaf ⟨20,33⟩ ⟨218,14⟩ ⟨1,-3⟩ 2)) (.leaf ⟨20,31⟩ ⟨212,6⟩ ⟨1,-3⟩ 2))))
private theorem c_72 : checkTwoVarTree true (638976) (671744) (16384) (16384) (-557056) (753664) (32768) (32768) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitX2 t_71 t_72
private theorem c_73 : checkTwoVarTree true (622592) (671744) (32768) (16384) (-557056) (753664) (32768) (32768) t_73 = true := combine_splitX2 (by decide) c_71 c_72
private def t_74 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨21,20⟩ ⟨144,-64⟩ ⟨0,-1⟩ 3) (.leaf ⟨6,11⟩ ⟨92,2⟩ ⟨0,-1⟩ 3)) (.leaf ⟨9,14⟩ ⟨136,8⟩ ⟨0,-1⟩ 4)) (.splitX3 (.leaf ⟨21,23⟩ ⟨218,-44⟩ ⟨1,-3⟩ 3) (.splitX2 (.leaf ⟨14,27⟩ ⟨212,28⟩ ⟨0,-5⟩ 4) (.leaf ⟨6,8⟩ ⟨98,4⟩ ⟨0,-1⟩ 4))))
private theorem c_74 : checkTwoVarTree true (606208) (696320) (16384) (8192) (-557056) (753664) (32768) (32768) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨13,20⟩ ⟨172,-28⟩ ⟨0,-1⟩ 5) (.leaf ⟨9,15⟩ ⟨164,16⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.leaf ⟨11,41⟩ ⟨154,12⟩ ⟨2,-4⟩ 2) (.leaf ⟨22,57⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,24⟩ ⟨212,24⟩ ⟨1,-3⟩ 2)))
private theorem c_75 : checkTwoVarTree true (606208) (712704) (16384) (8192) (-557056) (753664) (32768) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (606208) (704512) (16384) (16384) (-557056) (753664) (32768) (32768) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY2 (.leaf ⟨18,25⟩ ⟨218,12⟩ ⟨1,-3⟩ 5) (.leaf ⟨13,32⟩ ⟨144,-2⟩ ⟨0,-2⟩ 3))
private theorem c_77 : checkTwoVarTree true (638976) (704512) (16384) (16384) (-557056) (753664) (32768) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (622592) (704512) (32768) (16384) (-557056) (753664) (32768) (32768) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (622592) (688128) (32768) (32768) (-557056) (753664) (32768) (32768) t_79 = true := combine_splitY2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := .splitX2 t_70 t_79
private theorem c_80 : checkTwoVarTree true (589824) (688128) (65536) (32768) (-557056) (753664) (32768) (32768) t_80 = true := combine_splitX2 (by decide) c_70 c_79
private def t_81 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨82,0⟩ ⟨55,-214⟩ ⟨-6,-5⟩ 2) (.leaf ⟨19,18⟩ ⟨218,-64⟩ ⟨1,-2⟩ 3)) (.leaf ⟨128,0⟩ ⟨34,-123⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.leaf ⟨13,57⟩ ⟨128,0⟩ ⟨0,0⟩ 6) (.leaf ⟨7,58⟩ ⟨144,24⟩ ⟨0,0⟩ 3)) (.leaf ⟨6,11⟩ ⟨132,0⟩ ⟨0,-1⟩ 5)))
private theorem c_81 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-557056) (737280) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨17,57⟩ ⟨128,0⟩ ⟨0,0⟩ 4))) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨3,22⟩ ⟨210,56⟩ ⟨1,-3⟩ 4)) (.splitX2 (.leaf ⟨7,22⟩ ⟨170,-16⟩ ⟨0,-2⟩ 3) (.leaf ⟨9,16⟩ ⟨218,16⟩ ⟨1,-2⟩ 2))))
private theorem c_82 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-557056) (770048) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY3 t_81 t_82
private theorem c_83 : checkTwoVarTree true (540672) (737280) (16384) (16384) (-557056) (753664) (32768) (32768) t_83 = true := combine_splitY3 (by decide) c_81 c_82
private def t_84 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨26,57⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 .skip (.leaf ⟨6,18⟩ ⟨214,60⟩ ⟨1,-3⟩ 5)) (.leaf ⟨11,20⟩ ⟨214,16⟩ ⟨0,-4⟩ 3))) (.splitY3 (.leaf ⟨15,13⟩ ⟨184,-84⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨7,17⟩ ⟨154,12⟩ ⟨1,-3⟩ 2) (.splitX2 (.leaf ⟨3,5⟩ ⟨100,16⟩ ⟨0,-1⟩ 4) (.leaf ⟨3,9⟩ ⟨132,24⟩ ⟨0,-1⟩ 3)))))
private theorem c_84 : checkTwoVarTree true (573440) (737280) (16384) (16384) (-557056) (753664) (32768) (32768) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := .splitX2 t_83 t_84
private theorem c_85 : checkTwoVarTree true (557056) (737280) (32768) (16384) (-557056) (753664) (32768) (32768) t_85 = true := combine_splitX2 (by decide) c_83 c_84
private def t_86 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,17⟩ ⟨154,30⟩ ⟨1,-2⟩ 2) (.splitX3 (.splitX2 (.splitY2 .skip (.leaf ⟨6,13⟩ ⟨210,0⟩ ⟨-1,-4⟩ 6)) (.leaf ⟨7,18⟩ ⟨218,40⟩ ⟨2,-3⟩ 2)) (.leaf ⟨1,15⟩ ⟨214,72⟩ ⟨1,-2⟩ 4))) (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5) (.splitX3 (.leaf ⟨2,5⟩ ⟨85,1⟩ ⟨0,-1⟩ 5) (.leaf ⟨4,6⟩ ⟨148,0⟩ ⟨0,-1⟩ 4))))
private theorem c_86 : checkTwoVarTree true (540672) (770048) (16384) (16384) (-557056) (753664) (32768) (32768) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨4,7⟩ ⟨148,16⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,15⟩ ⟨178,2⟩ ⟨0,-2⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨196,56⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,10⟩ ⟨216,40⟩ ⟨1,-1⟩ 3)))
private theorem c_87 : checkTwoVarTree true (573440) (770048) (16384) (16384) (-557056) (753664) (32768) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitX2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (557056) (770048) (32768) (16384) (-557056) (753664) (32768) (32768) t_88 = true := combine_splitX2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := .splitY2 t_85 t_88
private theorem c_89 : checkTwoVarTree true (557056) (753664) (32768) (32768) (-557056) (753664) (32768) (32768) t_89 = true := combine_splitY2 (by decide) c_85 c_88
private def t_90 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨9,13⟩ ⟨184,4⟩ ⟨0,-1⟩ 5) (.leaf ⟨11,21⟩ ⟨218,56⟩ ⟨2,-3⟩ 3)) (.splitY3 (.leaf ⟨9,13⟩ ⟨202,8⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨7,6⟩ ⟨150,-28⟩ ⟨0,-1⟩ 4) (.leaf ⟨11,7⟩ ⟨192,-72⟩ ⟨0,-1⟩ 2)))) (.leaf ⟨11,16⟩ ⟨130,-18⟩ ⟨0,-2⟩ 4))
private theorem c_90 : checkTwoVarTree true (622592) (737280) (32768) (16384) (-557056) (753664) (32768) (32768) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨10,7⟩ ⟨200,-72⟩ ⟨0,-1⟩ 3) (.leaf ⟨5,7⟩ ⟨212,24⟩ ⟨0,-1⟩ 3)) (.leaf ⟨6,11⟩ ⟨212,40⟩ ⟨0,-1⟩ 3))
private theorem c_91 : checkTwoVarTree true (622592) (770048) (32768) (16384) (-557056) (753664) (32768) (32768) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (622592) (753664) (32768) (32768) (-557056) (753664) (32768) (32768) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitX2 t_89 t_92
private theorem c_93 : checkTwoVarTree true (589824) (753664) (65536) (32768) (-557056) (753664) (32768) (32768) t_93 = true := combine_splitX2 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .splitY2 t_80 t_93
private theorem c_94 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-557056) (753664) (32768) (32768) t_94 = true := combine_splitY2 (by decide) c_80 c_93
private def t_95 : TwoVarTree := .splitX3 t_65 t_94
private theorem c_95 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-589824) (753664) (65536) (32768) t_95 = true := combine_splitX3 (by decide) c_65 c_94
private def t_96 : TwoVarTree := .splitY3 t_38 t_95
private theorem c_96 : checkTwoVarTree true (589824) (720896) (65536) (65536) (-589824) (720896) (65536) (65536) t_96 = true := combine_splitY3 (by decide) c_38 c_95
private def t_97 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨19,36⟩ ⟨202,26⟩ ⟨1,-1⟩ 3) (.splitY3 (.leaf ⟨16,20⟩ ⟨172,10⟩ ⟨0,-1⟩ 3) (.leaf ⟨24,41⟩ ⟨152,-8⟩ ⟨0,0⟩ 4))) (.splitY2 (.leaf ⟨22,35⟩ ⟨162,0⟩ ⟨0,0⟩ 3) (.leaf ⟨15,21⟩ ⟨200,24⟩ ⟨0,-1⟩ 4))) (.splitX2 (.leaf ⟨25,35⟩ ⟨184,0⟩ ⟨0,0⟩ 3) (.leaf ⟨4,5⟩ ⟨42,6⟩ ⟨0,0⟩ 2)))
private theorem c_97 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-589824) (688128) (65536) (32768) t_97 = true := by decide +kernel
private def t_98 : TwoVarTree := (.splitY3 (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨15,25⟩ ⟨216,24⟩ ⟨1,-2⟩ 4)) (.leaf ⟨17,26⟩ ⟨214,20⟩ ⟨1,-1⟩ 3)) (.splitX3 (.leaf ⟨7,17⟩ ⟨148,46⟩ ⟨1,-1⟩ 4) (.leaf ⟨24,35⟩ ⟨146,-16⟩ ⟨0,0⟩ 4))) (.splitX3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨17,18⟩ ⟨218,-24⟩ ⟨1,-1⟩ 2)) (.leaf ⟨7,17⟩ ⟨154,36⟩ ⟨1,-1⟩ 3))))
private theorem c_98 : checkTwoVarTree true (671744) (671744) (16384) (16384) (-622592) (753664) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨9,24⟩ ⟨200,72⟩ ⟨1,-1⟩ 3) (.splitX3 (.splitX2 .skip (.leaf ⟨9,17⟩ ⟨218,36⟩ ⟨1,-1⟩ 3)) (.leaf ⟨13,20⟩ ⟨162,-12⟩ ⟨0,-2⟩ 5))) (.splitY3 (.leaf ⟨11,20⟩ ⟨212,60⟩ ⟨1,-1⟩ 2) (.splitX3 (.leaf ⟨8,17⟩ ⟨212,40⟩ ⟨1,-1⟩ 4) (.leaf ⟨11,20⟩ ⟨212,36⟩ ⟨1,-1⟩ 2))))
private theorem c_99 : checkTwoVarTree true (704512) (671744) (16384) (16384) (-622592) (753664) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := .splitX2 t_98 t_99
private theorem c_100 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-622592) (753664) (32768) (32768) t_100 = true := combine_splitX2 (by decide) c_98 c_99
private def t_101 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨17,25⟩ ⟨214,36⟩ ⟨1,-2⟩ 4) (.splitY3 (.leaf ⟨14,19⟩ ⟨192,20⟩ ⟨0,-1⟩ 3) (.leaf ⟨24,33⟩ ⟨128,0⟩ ⟨0,0⟩ 7))) (.splitY2 (.leaf ⟨6,10⟩ ⟨53,-3⟩ ⟨0,0⟩ 4) (.leaf ⟨10,18⟩ ⟨184,36⟩ ⟨0,-1⟩ 3)))
private theorem c_101 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-557056) (753664) (32768) (32768) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := .splitX3 t_100 t_101
private theorem c_102 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-589824) (753664) (65536) (32768) t_102 = true := combine_splitX3 (by decide) c_100 c_101
private def t_103 : TwoVarTree := .splitY3 t_97 t_102
private theorem c_103 : checkTwoVarTree true (688128) (671744) (32768) (16384) (-589824) (720896) (65536) (65536) t_103 = true := combine_splitY3 (by decide) c_97 c_102
private def t_104 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨12,28⟩ ⟨212,68⟩ ⟨1,-1⟩ 3) (.leaf ⟨10,19⟩ ⟨184,52⟩ ⟨0,-1⟩ 4)) (.leaf ⟨5,5⟩ ⟨56,0⟩ ⟨0,0⟩ 7))
private theorem c_104 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-589824) (688128) (65536) (32768) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨9,13⟩ ⟨76,-10⟩ ⟨0,-2⟩ 3) (.leaf ⟨13,14⟩ ⟨200,-8⟩ ⟨0,-1⟩ 3)) (.splitX3 (.leaf ⟨12,23⟩ ⟨218,42⟩ ⟨2,-4⟩ 4) (.leaf ⟨9,13⟩ ⟨94,-2⟩ ⟨0,-2⟩ 3)))
private theorem c_105 : checkTwoVarTree true (671744) (696320) (16384) (8192) (-622592) (753664) (32768) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := (.splitY3 (.splitX3 (.leaf ⟨12,12⟩ ⟨200,-36⟩ ⟨0,-1⟩ 4) (.leaf ⟨10,15⟩ ⟨204,24⟩ ⟨0,-1⟩ 3)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨13,19⟩ ⟨162,-14⟩ ⟨0,-4⟩ 3) (.leaf ⟨19,26⟩ ⟨178,-12⟩ ⟨0,-8⟩ 3)) (.leaf ⟨12,11⟩ ⟨186,-80⟩ ⟨0,-1⟩ 3)) (.leaf ⟨12,10⟩ ⟨212,-48⟩ ⟨0,-1⟩ 4)))
private theorem c_106 : checkTwoVarTree true (671744) (712704) (16384) (8192) (-622592) (753664) (32768) (32768) t_106 = true := by decide +kernel
private def t_107 : TwoVarTree := .splitY2 t_105 t_106
private theorem c_107 : checkTwoVarTree true (671744) (704512) (16384) (16384) (-622592) (753664) (32768) (32768) t_107 = true := combine_splitY2 (by decide) c_105 c_106
private def t_108 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 6) (.splitX3 (.splitX2 (.leaf ⟨9,9⟩ ⟨148,-34⟩ ⟨0,-1⟩ 3) (.leaf ⟨2,3⟩ ⟨134,0⟩ ⟨0,-1⟩ 3)) (.leaf ⟨0,0⟩ ⟨164,16⟩ ⟨0,-1⟩ 5))) (.splitY3 (.leaf ⟨7,14⟩ ⟨200,56⟩ ⟨0,-1⟩ 3) (.splitX3 (.leaf ⟨4,4⟩ ⟨154,0⟩ ⟨0,-1⟩ 5) (.leaf ⟨7,12⟩ ⟨200,46⟩ ⟨0,-1⟩ 3))))
private theorem c_108 : checkTwoVarTree true (704512) (704512) (16384) (16384) (-622592) (753664) (32768) (32768) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitX2 t_107 t_108
private theorem c_109 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-622592) (753664) (32768) (32768) t_109 = true := combine_splitX2 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨13,14⟩ ⟨204,-8⟩ ⟨0,-1⟩ 5) (.leaf ⟨10,14⟩ ⟨200,20⟩ ⟨0,-1⟩ 3)) (.leaf ⟨10,18⟩ ⟨200,40⟩ ⟨0,-1⟩ 3))
private theorem c_110 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-557056) (753664) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-589824) (753664) (65536) (32768) t_111 = true := combine_splitX3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY3 t_104 t_111
private theorem c_112 : checkTwoVarTree true (688128) (704512) (32768) (16384) (-589824) (720896) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_104 c_111
private def t_113 : TwoVarTree := .splitY2 t_103 t_112
private theorem c_113 : checkTwoVarTree true (688128) (688128) (32768) (32768) (-589824) (720896) (65536) (65536) t_113 = true := combine_splitY2 (by decide) c_103 c_112
private def t_114 : TwoVarTree := (.splitY3 (.splitX3 (.splitX2 (.leaf ⟨8,9⟩ ⟨104,4⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨11,10⟩ ⟨80,0⟩ ⟨0,0⟩ 2)) (.splitX3 (.splitX2 (.splitY2 (.leaf ⟨14,19⟩ ⟨218,14⟩ ⟨1,-1⟩ 2) (.leaf ⟨13,20⟩ ⟨144,-8⟩ ⟨0,0⟩ 5)) (.leaf ⟨4,5⟩ ⟨70,0⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨8,9⟩ ⟨128,8⟩ ⟨0,0⟩ 3) (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 2))))
private theorem c_114 : checkTwoVarTree true (753664) (671744) (32768) (16384) (-589824) (720896) (65536) (65536) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY3 (.leaf ⟨11,10⟩ ⟨144,0⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 7) (.leaf ⟨5,7⟩ ⟨176,48⟩ ⟨0,0⟩ 3)) (.leaf ⟨11,10⟩ ⟨176,0⟩ ⟨0,0⟩ 3)))
private theorem c_115 : checkTwoVarTree true (753664) (704512) (32768) (16384) (-589824) (720896) (65536) (65536) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitY2 t_114 t_115
private theorem c_116 : checkTwoVarTree true (753664) (688128) (32768) (32768) (-589824) (720896) (65536) (65536) t_116 = true := combine_splitY2 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitX2 t_113 t_116
private theorem c_117 : checkTwoVarTree true (720896) (688128) (65536) (32768) (-589824) (720896) (65536) (65536) t_117 = true := combine_splitX2 (by decide) c_113 c_116
private def t_118 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨7,18⟩ ⟨204,76⟩ ⟨0,-1⟩ 5) (.leaf ⟨8,11⟩ ⟨176,24⟩ ⟨0,0⟩ 2)) (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 2))
private theorem c_118 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-589824) (688128) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitX3 (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 4) (.splitX3 (.leaf ⟨11,10⟩ ⟨198,-78⟩ ⟨0,-1⟩ 5) (.leaf ⟨0,0⟩ ⟨144,0⟩ ⟨0,-1⟩ 3))) (.splitY3 (.leaf ⟨5,11⟩ ⟨200,60⟩ ⟨0,-1⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5))) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨0,-1⟩ 5)) (.splitX2 (.leaf ⟨7,14⟩ ⟨200,52⟩ ⟨0,-1⟩ 3) (.leaf ⟨4,7⟩ ⟨176,48⟩ ⟨0,0⟩ 2)))
private theorem c_119 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-589824) (753664) (65536) (32768) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitY3 t_118 t_119
private theorem c_120 : checkTwoVarTree true (688128) (737280) (32768) (16384) (-589824) (720896) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := (.splitY3 (.leaf ⟨10,11⟩ ⟨128,0⟩ ⟨0,0⟩ 5) (.splitX3 (.splitX2 (.leaf ⟨7,7⟩ ⟨212,-4⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 3)) (.leaf ⟨3,15⟩ ⟨128,0⟩ ⟨0,0⟩ 4)))
private theorem c_121 : checkTwoVarTree true (688128) (770048) (32768) (16384) (-589824) (720896) (65536) (65536) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := .splitY2 t_120 t_121
private theorem c_122 : checkTwoVarTree true (688128) (753664) (32768) (32768) (-589824) (720896) (65536) (65536) t_122 = true := combine_splitY2 (by decide) c_120 c_121
private def t_123 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2) (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,90⟩ ⟨0,-1⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨1,1⟩ ⟨16,0⟩ ⟨0,0⟩ 2))) (.leaf ⟨6,3⟩ ⟨184,-64⟩ ⟨0,0⟩ 7))
private theorem c_123 : checkTwoVarTree true (753664) (753664) (32768) (32768) (-589824) (720896) (65536) (65536) t_123 = true := by decide +kernel
private def t_124 : TwoVarTree := .splitX2 t_122 t_123
private theorem c_124 : checkTwoVarTree true (720896) (753664) (65536) (32768) (-589824) (720896) (65536) (65536) t_124 = true := combine_splitX2 (by decide) c_122 c_123
private def t_125 : TwoVarTree := .splitY2 t_117 t_124
private theorem c_125 : checkTwoVarTree true (720896) (720896) (65536) (65536) (-589824) (720896) (65536) (65536) t_125 = true := combine_splitY2 (by decide) c_117 c_124
private def t_126 : TwoVarTree := .splitX2 t_96 t_125
private theorem c_126 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-589824) (720896) (65536) (65536) t_126 = true := combine_splitX2 (by decide) c_96 c_125

def s3_tree_266 : TwoVarTree := t_126
theorem s3_cert_266 : checkTwoVarTree true (655360) (720896) (131072) (65536) (-589824) (720896) (65536) (65536) s3_tree_266 = true := c_126

end DualSmale
