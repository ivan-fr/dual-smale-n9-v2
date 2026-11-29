import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨124,-4⟩ ⟨11,-9⟩ ⟨0,0⟩ 1) (.leaf ⟨168,-16⟩ ⟨39,-32⟩ ⟨0,0⟩ 3)) (.leaf ⟨80,-2⟩ ⟨11,-8⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨128,0⟩ ⟨87,-79⟩ ⟨0,0⟩ 4) (.leaf ⟨13,9⟩ ⟨192,0⟩ ⟨0,0⟩ 5)))
private theorem c_0 : checkTwoVarTree true (851968) (589824) (65536) (65536) (589824) (688128) (65536) (32768) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨87,64⟩ ⟨48,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨136,0⟩ ⟨77,-53⟩ ⟨0,0⟩ 2) (.leaf ⟨53,36⟩ ⟨64,0⟩ ⟨0,0⟩ 3))) (.leaf ⟨144,-8⟩ ⟨63,-45⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨75,57⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,9⟩ ⟨192,0⟩ ⟨0,0⟩ 2)))
private theorem c_1 : checkTwoVarTree true (851968) (589824) (65536) (65536) (557056) (753664) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨73,50⟩ ⟨48,0⟩ ⟨0,0⟩ 3) (.splitY3 (.leaf ⟨160,-8⟩ ⟨64,-51⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨136,-8⟩ ⟨0,0⟩ ⟨48,-65⟩ 2) (.leaf ⟨152,-28⟩ ⟨80,-83⟩ ⟨0,0⟩ 3)))) (.leaf ⟨27,17⟩ ⟨20,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitX3 (.leaf ⟨36,-4⟩ ⟨22,-21⟩ ⟨0,0⟩ 2) (.leaf ⟨64,0⟩ ⟨43,-47⟩ ⟨0,0⟩ 3)) (.leaf ⟨13,9⟩ ⟨192,0⟩ ⟨0,0⟩ 2)))
private theorem c_2 : checkTwoVarTree true (851968) (589824) (65536) (65536) (622592) (737280) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitY3 (.leaf ⟨53,36⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨95,121⟩ ⟨0,0⟩ ⟨128,-4⟩ 3) (.splitX2 (.leaf ⟨56,87⟩ ⟨0,0⟩ ⟨112,8⟩ 2) (.leaf ⟨57,38⟩ ⟨64,0⟩ ⟨0,0⟩ 2))))
private theorem c_3 : checkTwoVarTree true (819200) (557056) (32768) (32768) (606208) (770048) (16384) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨160,-20⟩ ⟨0,0⟩ ⟨63,-102⟩ 4) (.leaf ⟨41,49⟩ ⟨0,0⟩ ⟨64,0⟩ 4)) (.splitY2 (.leaf ⟨81,99⟩ ⟨0,0⟩ ⟨128,0⟩ 8) (.splitX2 (.leafQ3 3) (.leaf ⟨128,-12⟩ ⟨104,-89⟩ ⟨0,0⟩ 3))))
private theorem c_4 : checkTwoVarTree true (819200) (557056) (32768) (32768) (638976) (770048) (16384) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := .splitX3 t_3 t_4
private theorem c_5 : checkTwoVarTree true (819200) (557056) (32768) (32768) (622592) (770048) (32768) (16384) t_5 = true := combine_splitX3 (by decide) c_3 c_4
private def t_6 : TwoVarTree := (.splitX3 (.leaf ⟨46,29⟩ ⟨40,0⟩ ⟨0,0⟩ 3) (.leaf ⟨27,17⟩ ⟨32,0⟩ ⟨0,0⟩ 4))
private theorem c_6 : checkTwoVarTree true (884736) (557056) (32768) (32768) (622592) (770048) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitX2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (851968) (557056) (65536) (32768) (622592) (770048) (32768) (16384) t_7 = true := combine_splitX2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨132,-16⟩ ⟨100,-97⟩ ⟨0,0⟩ 2) (.leaf ⟨75,57⟩ ⟨128,0⟩ ⟨0,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨75,55⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨50,39⟩ ⟨80,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leafQ3 7) (.leaf ⟨76,55⟩ ⟨116,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨49,39⟩ ⟨100,0⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4)))))
private theorem c_8 : checkTwoVarTree true (819200) (622592) (32768) (32768) (622592) (770048) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip)
private theorem c_9 : checkTwoVarTree true (884736) (622592) (32768) (32768) (622592) (770048) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitX2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (851968) (622592) (65536) (32768) (622592) (770048) (32768) (16384) t_10 = true := combine_splitX2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitY2 t_7 t_10
private theorem c_11 : checkTwoVarTree true (851968) (589824) (65536) (65536) (622592) (770048) (32768) (16384) t_11 = true := combine_splitY2 (by decide) c_7 c_10
private def t_12 : TwoVarTree := .splitY3 t_2 t_11
private theorem c_12 : checkTwoVarTree true (851968) (589824) (65536) (65536) (622592) (753664) (32768) (32768) t_12 = true := combine_splitY3 (by decide) c_2 c_11
private def t_13 : TwoVarTree := .splitX3 t_1 t_12
private theorem c_13 : checkTwoVarTree true (851968) (589824) (65536) (65536) (589824) (753664) (65536) (32768) t_13 = true := combine_splitX3 (by decide) c_1 c_12
private def t_14 : TwoVarTree := .splitY3 t_0 t_13
private theorem c_14 : checkTwoVarTree true (851968) (589824) (65536) (65536) (589824) (720896) (65536) (65536) t_14 = true := combine_splitY3 (by decide) c_0 c_13
private def t_15 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨20,-15⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨11,-7⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨102,77⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.leaf ⟨13,9⟩ ⟨192,0⟩ ⟨0,0⟩ 3)))
private theorem c_15 : checkTwoVarTree true (851968) (589824) (65536) (65536) (688128) (671744) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨160,-6⟩ ⟨39,-31⟩ ⟨0,0⟩ 2) (.leaf ⟨152,-28⟩ ⟨49,-50⟩ ⟨0,0⟩ 8)) (.splitY3 (.splitY2 (.leaf ⟨74,-2⟩ ⟨0,0⟩ ⟨17,-18⟩ 2) (.leaf ⟨168,-24⟩ ⟨56,-53⟩ ⟨0,0⟩ 4)) (.leaf ⟨90,91⟩ ⟨0,0⟩ ⟨128,0⟩ 4))) (.leaf ⟨27,17⟩ ⟨20,0⟩ ⟨0,0⟩ 3))
private theorem c_16 : checkTwoVarTree true (851968) (557056) (65536) (32768) (688128) (704512) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨102,77⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨102,77⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.splitY2 (.leaf ⟨103,76⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨101,79⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 4) .skip))
private theorem c_17 : checkTwoVarTree true (851968) (622592) (65536) (32768) (688128) (704512) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (851968) (589824) (65536) (65536) (688128) (704512) (32768) (16384) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_15 t_18
private theorem c_19 : checkTwoVarTree true (851968) (589824) (65536) (65536) (688128) (688128) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_15 c_18
private def t_20 : TwoVarTree := (.splitY3 (.leaf ⟨116,-16⟩ ⟨0,0⟩ ⟨17,-20⟩ 6) (.splitY2 (.leaf ⟨84,-8⟩ ⟨0,0⟩ ⟨15,-18⟩ 3) (.splitX2 (.leaf ⟨158,147⟩ ⟨0,0⟩ ⟨96,0⟩ 3) (.leaf ⟨126,-16⟩ ⟨35,-30⟩ ⟨0,0⟩ 2))))
private theorem c_20 : checkTwoVarTree true (819200) (557056) (32768) (32768) (737280) (671744) (16384) (16384) t_20 = true := by decide +kernel
private def t_21 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨132,-16⟩ ⟨0,0⟩ ⟨18,-19⟩ 4)) (.splitX2 (.leaf ⟨184,-16⟩ ⟨0,0⟩ ⟨51,-55⟩ 8) (.leaf ⟨4,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 8))) (.splitY2 (.splitX2 .skip (.leaf ⟨96,85⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨51,-52⟩ 3))))
private theorem c_21 : checkTwoVarTree true (819200) (557056) (32768) (32768) (770048) (671744) (16384) (16384) t_21 = true := by decide +kernel
private def t_22 : TwoVarTree := .splitX3 t_20 t_21
private theorem c_22 : checkTwoVarTree true (819200) (557056) (32768) (32768) (753664) (671744) (32768) (16384) t_22 = true := combine_splitX3 (by decide) c_20 c_21
private def t_23 : TwoVarTree := (.leaf ⟨27,17⟩ ⟨20,0⟩ ⟨0,0⟩ 2)
private theorem c_23 : checkTwoVarTree true (884736) (557056) (32768) (32768) (737280) (671744) (16384) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨200,-16⟩ ⟨19,-15⟩ ⟨0,0⟩ 4) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨176,-16⟩ ⟨32,-27⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3)))
private theorem c_24 : checkTwoVarTree true (884736) (557056) (32768) (32768) (770048) (663552) (16384) (8192) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨4,0⟩ ⟨0,0⟩ ⟨1,-1⟩ 3) (.splitX3 (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leafQ3 3))) (.splitX2 (.leaf ⟨176,-8⟩ ⟨59,-43⟩ ⟨0,0⟩ 4) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_25 : checkTwoVarTree true (884736) (557056) (32768) (32768) (770048) (679936) (16384) (8192) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (884736) (557056) (32768) (32768) (770048) (671744) (16384) (16384) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := .splitX3 t_23 t_26
private theorem c_27 : checkTwoVarTree true (884736) (557056) (32768) (32768) (753664) (671744) (32768) (16384) t_27 = true := combine_splitX3 (by decide) c_23 c_26
private def t_28 : TwoVarTree := .splitX2 t_22 t_27
private theorem c_28 : checkTwoVarTree true (851968) (557056) (65536) (32768) (753664) (671744) (32768) (16384) t_28 = true := combine_splitX2 (by decide) c_22 c_27
private def t_29 : TwoVarTree := (.splitY3 (.leaf ⟨128,0⟩ ⟨53,-51⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨103,76⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨101,79⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_29 : checkTwoVarTree true (819200) (622592) (32768) (32768) (737280) (671744) (16384) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨50,-53⟩ 6) (.leaf ⟨104,75⟩ ⟨58,0⟩ ⟨0,0⟩ 7)) (.leaf ⟨128,0⟩ ⟨79,-72⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨96,85⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨128,0⟩ ⟨84,-69⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨96,85⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX3 (.leafQ3 3) (.leafQ3 3)))))
private theorem c_30 : checkTwoVarTree true (819200) (622592) (32768) (32768) (770048) (671744) (16384) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX3 t_29 t_30
private theorem c_31 : checkTwoVarTree true (819200) (622592) (32768) (32768) (753664) (671744) (32768) (16384) t_31 = true := combine_splitX3 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 2) .skip) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip) .skip)))
private theorem c_32 : checkTwoVarTree true (884736) (622592) (32768) (32768) (753664) (671744) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitX2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (851968) (622592) (65536) (32768) (753664) (671744) (32768) (16384) t_33 = true := combine_splitX2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := .splitY2 t_28 t_33
private theorem c_34 : checkTwoVarTree true (851968) (589824) (65536) (65536) (753664) (671744) (32768) (16384) t_34 = true := combine_splitY2 (by decide) c_28 c_33
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨24,-29⟩ 2) (.leaf ⟨93,88⟩ ⟨0,0⟩ ⟨128,0⟩ 4)) (.splitY2 (.leaf ⟨92,89⟩ ⟨0,0⟩ ⟨128,0⟩ 6) (.splitX2 (.leafQ3 3) (.leaf ⟨92,89⟩ ⟨0,0⟩ ⟨128,0⟩ 3)))) (.splitY3 (.splitY2 .skip (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨74,-79⟩ 4)) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨72,-79⟩ 3)))
private theorem c_35 : checkTwoVarTree true (819200) (557056) (32768) (32768) (753664) (704512) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := (.splitY3 (.leaf ⟨27,17⟩ ⟨20,0⟩ ⟨0,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨49,-56⟩ 2) (.splitX3 (.leafQ3 4) (.leafQ3 3))) (.splitX2 (.leaf ⟨107,71⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))))
private theorem c_36 : checkTwoVarTree true (884736) (557056) (32768) (32768) (737280) (704512) (16384) (16384) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨95,86⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leaf ⟨128,0⟩ ⟨59,-42⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_37 : checkTwoVarTree true (884736) (557056) (32768) (32768) (770048) (696320) (16384) (8192) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨99,-90⟩ 2) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-3⟩ 2)))
private theorem c_38 : checkTwoVarTree true (884736) (557056) (32768) (32768) (770048) (712704) (16384) (8192) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitY3 t_37 t_38
private theorem c_39 : checkTwoVarTree true (884736) (557056) (32768) (32768) (770048) (704512) (16384) (16384) t_39 = true := combine_splitY3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitX3 t_36 t_39
private theorem c_40 : checkTwoVarTree true (884736) (557056) (32768) (32768) (753664) (704512) (32768) (16384) t_40 = true := combine_splitX3 (by decide) c_36 c_39
private def t_41 : TwoVarTree := .splitX2 t_35 t_40
private theorem c_41 : checkTwoVarTree true (851968) (557056) (65536) (32768) (753664) (704512) (32768) (16384) t_41 = true := combine_splitX2 (by decide) c_35 c_40
private def t_42 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨93,88⟩ ⟨0,0⟩ ⟨128,0⟩ 2) (.leaf ⟨168,-16⟩ ⟨82,-71⟩ ⟨0,0⟩ 3)) (.leaf ⟨101,79⟩ ⟨128,0⟩ ⟨0,0⟩ 6)) (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨41,-49⟩ 5) (.leaf ⟨104,75⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4))))
private theorem c_42 : checkTwoVarTree true (819200) (622592) (32768) (32768) (737280) (704512) (16384) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨75,-75⟩ 3)) (.splitX2 (.leafQ3 5) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨105,-92⟩ 3) (.leaf ⟨80,74⟩ ⟨7,1⟩ ⟨128,0⟩ 4)))
private theorem c_43 : checkTwoVarTree true (819200) (622592) (32768) (32768) (770048) (704512) (16384) (16384) t_43 = true := by decide +kernel
private def t_44 : TwoVarTree := .splitX3 t_42 t_43
private theorem c_44 : checkTwoVarTree true (819200) (622592) (32768) (32768) (753664) (704512) (32768) (16384) t_44 = true := combine_splitX3 (by decide) c_42 c_43
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) .skip) .skip)))
private theorem c_45 : checkTwoVarTree true (884736) (622592) (32768) (32768) (753664) (704512) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (851968) (622592) (65536) (32768) (753664) (704512) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_41 t_46
private theorem c_47 : checkTwoVarTree true (851968) (589824) (65536) (65536) (753664) (704512) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_41 c_46
private def t_48 : TwoVarTree := .splitY3 t_34 t_47
private theorem c_48 : checkTwoVarTree true (851968) (589824) (65536) (65536) (753664) (688128) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_34 c_47
private def t_49 : TwoVarTree := .splitX3 t_19 t_48
private theorem c_49 : checkTwoVarTree true (851968) (589824) (65536) (65536) (720896) (688128) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_19 c_48
private def t_50 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨119,142⟩ ⟨0,0⟩ ⟨96,0⟩ 3) (.leaf ⟨105,73⟩ ⟨128,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨86,95⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨89,92⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨89,92⟩ ⟨0,0⟩ ⟨128,0⟩ 3)) (.splitY2 (.leaf ⟨88,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 3) (.leaf ⟨88,93⟩ ⟨0,0⟩ ⟨128,0⟩ 4)))))
private theorem c_50 : checkTwoVarTree true (819200) (557056) (32768) (32768) (688128) (737280) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := (.splitX3 (.leaf ⟨27,17⟩ ⟨32,0⟩ ⟨0,0⟩ 3) (.splitY3 (.splitY2 (.leaf ⟨32,0⟩ ⟨15,-11⟩ ⟨0,0⟩ 2) (.splitX2 (.leaf ⟨88,-8⟩ ⟨43,-34⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leaf ⟨88,93⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨136,-8⟩ ⟨84,-65⟩ ⟨0,0⟩ 5) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))))
private theorem c_51 : checkTwoVarTree true (884736) (557056) (32768) (32768) (688128) (737280) (32768) (16384) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .splitX2 t_50 t_51
private theorem c_52 : checkTwoVarTree true (851968) (557056) (65536) (32768) (688128) (737280) (32768) (16384) t_52 = true := combine_splitX2 (by decide) c_50 c_51
private def t_53 : TwoVarTree := (.splitY3 (.leaf ⟨102,77⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.splitY2 (.splitX2 (.leaf ⟨93,71⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨104,75⟩ ⟨120,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨75,58⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_53 : checkTwoVarTree true (819200) (622592) (32768) (32768) (671744) (737280) (16384) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leaf ⟨104,75⟩ ⟨112,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨73,58⟩ ⟨110,0⟩ ⟨0,0⟩ 3) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2)))
private theorem c_54 : checkTwoVarTree true (819200) (622592) (32768) (32768) (704512) (729088) (16384) (8192) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leaf ⟨76,55⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leafQ3 6) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))
private theorem c_55 : checkTwoVarTree true (819200) (622592) (32768) (32768) (704512) (745472) (16384) (8192) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY3 t_54 t_55
private theorem c_56 : checkTwoVarTree true (819200) (622592) (32768) (32768) (704512) (737280) (16384) (16384) t_56 = true := combine_splitY3 (by decide) c_54 c_55
private def t_57 : TwoVarTree := .splitX3 t_53 t_56
private theorem c_57 : checkTwoVarTree true (819200) (622592) (32768) (32768) (688128) (737280) (32768) (16384) t_57 = true := combine_splitX3 (by decide) c_53 c_56
private def t_58 : TwoVarTree := (.splitX3 (.leaf ⟨13,9⟩ ⟨128,0⟩ ⟨0,0⟩ 4) (.splitY3 (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip)))
private theorem c_58 : checkTwoVarTree true (884736) (622592) (32768) (32768) (688128) (737280) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitX2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (851968) (622592) (65536) (32768) (688128) (737280) (32768) (16384) t_59 = true := combine_splitX2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY2 t_52 t_59
private theorem c_60 : checkTwoVarTree true (851968) (589824) (65536) (65536) (688128) (737280) (32768) (16384) t_60 = true := combine_splitY2 (by decide) c_52 c_59
private def t_61 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨85,96⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2)))) (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 .skip (.leafQ3 3)))) (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leafQ3 3))) (.splitY2 .skip (.leafQ3 4))))
private theorem c_61 : checkTwoVarTree true (819200) (557056) (32768) (32768) (688128) (770048) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨109,67⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨120,-16⟩ ⟨74,-67⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨13,8⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨79,52⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))))
private theorem c_62 : checkTwoVarTree true (884736) (557056) (32768) (32768) (671744) (770048) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leaf ⟨107,71⟩ ⟨128,0⟩ ⟨0,0⟩ 3) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨128,-16⟩ ⟨0,0⟩ ⟨79,-117⟩ 5) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨11,-4⟩ 2))))
private theorem c_63 : checkTwoVarTree true (884736) (557056) (32768) (32768) (704512) (770048) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (884736) (557056) (32768) (32768) (688128) (770048) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (851968) (557056) (65536) (32768) (688128) (770048) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leaf ⟨76,55⟩ ⟨108,0⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨49,39⟩ ⟨92,0⟩ ⟨0,0⟩ 4) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 2))) (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨12,9⟩ ⟨128,0⟩ ⟨0,0⟩ 3))))
private theorem c_66 : checkTwoVarTree true (819200) (622592) (32768) (32768) (671744) (770048) (16384) (16384) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 7))) (.splitY2 (.leaf ⟨73,81⟩ ⟨5,1⟩ ⟨176,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3))))
private theorem c_67 : checkTwoVarTree true (819200) (622592) (32768) (32768) (704512) (770048) (16384) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (819200) (622592) (32768) (32768) (688128) (770048) (32768) (16384) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨13,9⟩ ⟨176,0⟩ ⟨0,0⟩ 3) .skip) (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 2) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip)))
private theorem c_69 : checkTwoVarTree true (884736) (622592) (32768) (32768) (688128) (770048) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (851968) (622592) (65536) (32768) (688128) (770048) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_65 t_70
private theorem c_71 : checkTwoVarTree true (851968) (589824) (65536) (65536) (688128) (770048) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_65 c_70
private def t_72 : TwoVarTree := .splitY3 t_60 t_71
private theorem c_72 : checkTwoVarTree true (851968) (589824) (65536) (65536) (688128) (753664) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_60 c_71
private def t_73 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.leaf ⟨91,90⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY2 .skip (.leaf ⟨90,91⟩ ⟨0,0⟩ ⟨128,0⟩ 7))) .skip)
private theorem c_73 : checkTwoVarTree true (819200) (557056) (32768) (32768) (753664) (737280) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨91,90⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.leaf ⟨107,71⟩ ⟨128,0⟩ ⟨0,0⟩ 2) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_74 : checkTwoVarTree true (884736) (557056) (32768) (32768) (737280) (729088) (16384) (8192) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 4) (.leaf ⟨13,8⟩ ⟨176,0⟩ ⟨0,0⟩ 2)))
private theorem c_75 : checkTwoVarTree true (884736) (557056) (32768) (32768) (737280) (745472) (16384) (8192) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY3 t_74 t_75
private theorem c_76 : checkTwoVarTree true (884736) (557056) (32768) (32768) (737280) (737280) (16384) (16384) t_76 = true := combine_splitY3 (by decide) c_74 c_75
private def t_77 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 4)) (.splitX2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨15,-3⟩ 2))) .skip)
private theorem c_77 : checkTwoVarTree true (884736) (557056) (32768) (32768) (770048) (737280) (16384) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX3 t_76 t_77
private theorem c_78 : checkTwoVarTree true (884736) (557056) (32768) (32768) (753664) (737280) (32768) (16384) t_78 = true := combine_splitX3 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitX2 t_73 t_78
private theorem c_79 : checkTwoVarTree true (851968) (557056) (65536) (32768) (753664) (737280) (32768) (16384) t_79 = true := combine_splitX2 (by decide) c_73 c_78
private def t_80 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 3) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_80 : checkTwoVarTree true (819200) (622592) (32768) (32768) (737280) (729088) (16384) (8192) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitY2 (.leaf ⟨67,68⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.splitX2 (.leafQ3 2) (.leafQ3 3)))
private theorem c_81 : checkTwoVarTree true (819200) (622592) (32768) (32768) (737280) (745472) (16384) (8192) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := .splitY3 t_80 t_81
private theorem c_82 : checkTwoVarTree true (819200) (622592) (32768) (32768) (737280) (737280) (16384) (16384) t_82 = true := combine_splitY3 (by decide) c_80 c_81
private def t_83 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 3)) (.splitX2 (.leafQ3 2) (.leafQ3 3))) .skip)
private theorem c_83 : checkTwoVarTree true (819200) (622592) (32768) (32768) (770048) (737280) (16384) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := .splitX3 t_82 t_83
private theorem c_84 : checkTwoVarTree true (819200) (622592) (32768) (32768) (753664) (737280) (32768) (16384) t_84 = true := combine_splitX3 (by decide) c_82 c_83
private def t_85 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 3) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨13,9⟩ ⟨144,0⟩ ⟨0,0⟩ 4) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) .skip) .skip) .skip))
private theorem c_85 : checkTwoVarTree true (884736) (622592) (32768) (32768) (753664) (737280) (32768) (16384) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := .splitX2 t_84 t_85
private theorem c_86 : checkTwoVarTree true (851968) (622592) (65536) (32768) (753664) (737280) (32768) (16384) t_86 = true := combine_splitX2 (by decide) c_84 c_85
private def t_87 : TwoVarTree := .splitY2 t_79 t_86
private theorem c_87 : checkTwoVarTree true (851968) (589824) (65536) (65536) (753664) (737280) (32768) (16384) t_87 = true := combine_splitY2 (by decide) c_79 c_86
private def t_88 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 4))) .skip) .skip)) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 5) (.splitX2 (.leafQ3 2) (.leafQ3 3))) .skip) .skip) (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) .skip) .skip)))
private theorem c_88 : checkTwoVarTree true (851968) (589824) (65536) (65536) (753664) (770048) (32768) (16384) t_88 = true := by decide +kernel
private def t_89 : TwoVarTree := .splitY3 t_87 t_88
private theorem c_89 : checkTwoVarTree true (851968) (589824) (65536) (65536) (753664) (753664) (32768) (32768) t_89 = true := combine_splitY3 (by decide) c_87 c_88
private def t_90 : TwoVarTree := .splitX3 t_72 t_89
private theorem c_90 : checkTwoVarTree true (851968) (589824) (65536) (65536) (720896) (753664) (65536) (32768) t_90 = true := combine_splitX3 (by decide) c_72 c_89
private def t_91 : TwoVarTree := .splitY3 t_49 t_90
private theorem c_91 : checkTwoVarTree true (851968) (589824) (65536) (65536) (720896) (720896) (65536) (65536) t_91 = true := combine_splitY3 (by decide) c_49 c_90
private def t_92 : TwoVarTree := .splitX3 t_14 t_91
private theorem c_92 : checkTwoVarTree true (851968) (589824) (65536) (65536) (655360) (720896) (131072) (65536) t_92 = true := combine_splitX3 (by decide) c_14 c_91
private def t_93 : TwoVarTree := .skip
private theorem c_93 : checkTwoVarTree true (983040) (589824) (65536) (65536) (655360) (720896) (131072) (65536) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitX2 t_92 t_93
private theorem c_94 : checkTwoVarTree true (917504) (589824) (131072) (65536) (655360) (720896) (131072) (65536) t_94 = true := combine_splitX2 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 4))))))
private theorem c_95 : checkTwoVarTree true (819200) (671744) (32768) (16384) (589824) (720896) (65536) (65536) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 1) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4)))
private theorem c_96 : checkTwoVarTree true (819200) (704512) (32768) (16384) (589824) (720896) (65536) (65536) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (819200) (688128) (32768) (32768) (589824) (720896) (65536) (65536) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .skip
private theorem c_98 : checkTwoVarTree true (884736) (688128) (32768) (32768) (589824) (720896) (65536) (65536) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := .splitX2 t_97 t_98
private theorem c_99 : checkTwoVarTree true (851968) (688128) (65536) (32768) (589824) (720896) (65536) (65536) t_99 = true := combine_splitX2 (by decide) c_97 c_98
private def t_100 : TwoVarTree := (.splitY2 (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.splitY3 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 4)))) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 5))
private theorem c_100 : checkTwoVarTree true (819200) (688128) (32768) (32768) (688128) (688128) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 1)) (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨64,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨64,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3)) (.splitY2 (.splitX2 (.leaf ⟨83,70⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip))))
private theorem c_101 : checkTwoVarTree true (819200) (688128) (32768) (32768) (753664) (671744) (32768) (16384) t_101 = true := by decide +kernel
private def t_102 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨83,70⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨73,61⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 4))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨83,70⟩ ⟨128,0⟩ ⟨0,0⟩ 4) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 5) .skip))))
private theorem c_102 : checkTwoVarTree true (819200) (688128) (32768) (32768) (753664) (704512) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (819200) (688128) (32768) (32768) (753664) (688128) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := .splitX3 t_100 t_103
private theorem c_104 : checkTwoVarTree true (819200) (688128) (32768) (32768) (720896) (688128) (65536) (32768) t_104 = true := combine_splitX3 (by decide) c_100 c_103
private def t_105 : TwoVarTree := .skip
private theorem c_105 : checkTwoVarTree true (884736) (688128) (32768) (32768) (720896) (688128) (65536) (32768) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitX2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (851968) (688128) (65536) (32768) (720896) (688128) (65536) (32768) t_106 = true := combine_splitX2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨6,5⟩ ⟨64,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 3) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2))) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨73,61⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨128,0⟩ ⟨0,0⟩ 2) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3)))) .skip)
private theorem c_107 : checkTwoVarTree true (851968) (688128) (65536) (32768) (688128) (737280) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨128,0⟩ ⟨0,0⟩ 1) .skip) (.leaf ⟨6,5⟩ ⟨136,0⟩ ⟨0,0⟩ 2)) (.splitY2 (.splitX2 (.leafQ3 4) .skip) (.leaf ⟨6,5⟩ ⟨128,0⟩ ⟨0,0⟩ 3))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 6) .skip)) (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 3) .skip)))) .skip)
private theorem c_108 : checkTwoVarTree true (851968) (688128) (65536) (32768) (688128) (770048) (32768) (16384) t_108 = true := by decide +kernel
private def t_109 : TwoVarTree := .splitY3 t_107 t_108
private theorem c_109 : checkTwoVarTree true (851968) (688128) (65536) (32768) (688128) (753664) (32768) (32768) t_109 = true := combine_splitY3 (by decide) c_107 c_108
private def t_110 : TwoVarTree := (.splitY3 (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨49,41⟩ ⟨128,0⟩ ⟨0,0⟩ 3) .skip) (.splitX2 (.leaf ⟨6,5⟩ ⟨112,0⟩ ⟨0,0⟩ 2) .skip)) (.splitY2 (.splitX2 (.leafQ3 3) .skip) (.splitX2 (.leafQ3 3) .skip))) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 3) .skip)) .skip)) .skip) (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 2) .skip) (.splitX2 (.leafQ3 3) .skip)) .skip) .skip) .skip))
private theorem c_110 : checkTwoVarTree true (851968) (688128) (65536) (32768) (753664) (753664) (32768) (32768) t_110 = true := by decide +kernel
private def t_111 : TwoVarTree := .splitX3 t_109 t_110
private theorem c_111 : checkTwoVarTree true (851968) (688128) (65536) (32768) (720896) (753664) (65536) (32768) t_111 = true := combine_splitX3 (by decide) c_109 c_110
private def t_112 : TwoVarTree := .splitY3 t_106 t_111
private theorem c_112 : checkTwoVarTree true (851968) (688128) (65536) (32768) (720896) (720896) (65536) (65536) t_112 = true := combine_splitY3 (by decide) c_106 c_111
private def t_113 : TwoVarTree := .splitX3 t_99 t_112
private theorem c_113 : checkTwoVarTree true (851968) (688128) (65536) (32768) (655360) (720896) (131072) (65536) t_113 = true := combine_splitX3 (by decide) c_99 c_112
private def t_114 : TwoVarTree := .skip
private theorem c_114 : checkTwoVarTree true (851968) (753664) (65536) (32768) (655360) (720896) (131072) (65536) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := .splitY2 t_113 t_114
private theorem c_115 : checkTwoVarTree true (851968) (720896) (65536) (65536) (655360) (720896) (131072) (65536) t_115 = true := combine_splitY2 (by decide) c_113 c_114
private def t_116 : TwoVarTree := .skip
private theorem c_116 : checkTwoVarTree true (983040) (720896) (65536) (65536) (655360) (720896) (131072) (65536) t_116 = true := by decide +kernel
private def t_117 : TwoVarTree := .splitX2 t_115 t_116
private theorem c_117 : checkTwoVarTree true (917504) (720896) (131072) (65536) (655360) (720896) (131072) (65536) t_117 = true := combine_splitX2 (by decide) c_115 c_116
private def t_118 : TwoVarTree := .splitY2 t_94 t_117
private theorem c_118 : checkTwoVarTree true (917504) (655360) (131072) (131072) (655360) (720896) (131072) (65536) t_118 = true := combine_splitY2 (by decide) c_94 c_117

def s3_tree_388 : TwoVarTree := t_118
theorem s3_cert_388 : checkTwoVarTree true (917504) (655360) (131072) (131072) (655360) (720896) (131072) (65536) s3_tree_388 = true := c_118

end DualSmale
