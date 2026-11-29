import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-917504) (-917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-655360) (-983040) (131072) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := .skip
private theorem c_2 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-720896) (-884736) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .skip
private theorem c_3 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-819200) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .skip
private theorem c_4 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-688128) (-835584) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨13,-40⟩ ⟨0,0⟩ 4))))) (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨48,8⟩ ⟨9,-19⟩ ⟨0,0⟩ 4)) (.splitX2 (.splitX3 .skip (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨124,16⟩ 4)) (.leaf ⟨120,16⟩ ⟨27,-61⟩ ⟨0,0⟩ 3)))) (.splitY2 (.splitX2 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨15,0⟩ ⟨2,-5⟩ ⟨0,0⟩ 3))) (.leaf ⟨54,2⟩ ⟨9,-19⟩ ⟨0,0⟩ 5)) (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-38⟩ ⟨0,0⟩ 3) (.leaf ⟨122,20⟩ ⟨27,-61⟩ ⟨0,0⟩ 3)))))
private theorem c_5 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-688128) (-802816) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 (.splitX3 .skip (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨112,-8⟩ 2)) (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨112,10⟩ 7)) (.splitX2 (.leaf ⟨64,0⟩ ⟨7,-31⟩ ⟨0,0⟩ 3) (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨108,-4⟩ 5))))
private theorem c_6 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-704512) (-802816) (16384) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨5,-20⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨128,4⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨116,6⟩ 4) (.splitY2 (.leaf ⟨36,1⟩ ⟨5,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨110,4⟩ 5))))) (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-63⟩ ⟨0,0⟩ 4) (.leaf ⟨140,18⟩ ⟨27,-93⟩ ⟨0,0⟩ 4)))
private theorem c_7 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-671744) (-811008) (16384) (8192) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨128,8⟩ 7) (.leaf ⟨64,0⟩ ⟨5,-20⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨118,10⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨112,16⟩ 5)) (.leaf ⟨34,0⟩ ⟨5,-16⟩ ⟨0,0⟩ 7))) (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-63⟩ ⟨0,0⟩ 3) (.leaf ⟨136,18⟩ ⟨27,-93⟩ ⟨0,0⟩ 4)))
private theorem c_8 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-671744) (-794624) (16384) (8192) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-671744) (-802816) (16384) (16384) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX3 t_6 t_9
private theorem c_10 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-688128) (-802816) (32768) (16384) t_10 = true := combine_splitX3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨108,0⟩ ⟨22,-61⟩ ⟨0,0⟩ 4) .skip) .skip)) (.splitY2 (.splitX2 (.leaf ⟨112,0⟩ ⟨22,-61⟩ ⟨0,0⟩ 5) .skip) .skip))
private theorem c_11 : checkTwoVarTree false (622592) (884736) (32768) (32768) (-688128) (-802816) (32768) (16384) t_11 = true := by decide +kernel
private def t_12 : TwoVarTree := .splitX2 t_10 t_11
private theorem c_12 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-688128) (-802816) (32768) (16384) t_12 = true := combine_splitX2 (by decide) c_10 c_11
private def t_13 : TwoVarTree := .splitY2 t_5 t_12
private theorem c_13 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-688128) (-802816) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_5 c_12
private def t_14 : TwoVarTree := .splitY3 t_4 t_13
private theorem c_14 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-688128) (-819200) (32768) (32768) t_14 = true := combine_splitY3 (by decide) c_4 c_13
private def t_15 : TwoVarTree := .splitX3 t_3 t_14
private theorem c_15 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-720896) (-819200) (65536) (32768) t_15 = true := combine_splitX3 (by decide) c_3 c_14
private def t_16 : TwoVarTree := .splitY3 t_2 t_15
private theorem c_16 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-720896) (-851968) (65536) (65536) t_16 = true := combine_splitY3 (by decide) c_2 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 .skip (.splitX2 .skip (.splitY2 .skip (.leaf ⟨118,4⟩ ⟨13,-40⟩ ⟨0,0⟩ 3))))))) (.leaf ⟨158,68⟩ ⟨4,-3⟩ ⟨1,0⟩ 3))
private theorem c_17 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-589824) (-884736) (65536) (32768) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨7,-24⟩ ⟨0,0⟩ 6) (.leaf ⟨128,0⟩ ⟨8,-23⟩ ⟨0,0⟩ 6)) (.splitX2 (.leaf ⟨182,-44⟩ ⟨0,0⟩ ⟨1,-1⟩ 4) (.splitY3 (.splitX3 (.splitY3 .skip (.leaf ⟨128,0⟩ ⟨13,-40⟩ ⟨0,0⟩ 6)) (.splitY2 (.leaf ⟨140,0⟩ ⟨14,-41⟩ ⟨0,0⟩ 3) (.leaf ⟨114,4⟩ ⟨13,-40⟩ ⟨0,0⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨13,-40⟩ ⟨0,0⟩ 5) (.leaf ⟨60,8⟩ ⟨7,-21⟩ ⟨0,0⟩ 3)))))
private theorem c_18 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-622592) (-819200) (32768) (32768) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitY2 (.leaf ⟨162,32⟩ ⟨7,-11⟩ ⟨1,0⟩ 4) (.splitX2 (.leaf ⟨90,4⟩ ⟨7,-24⟩ ⟨0,0⟩ 5) (.leaf ⟨66,-27⟩ ⟨-5,-24⟩ ⟨0,0⟩ 4)))
private theorem c_19 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-557056) (-819200) (32768) (32768) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX3 t_18 t_19
private theorem c_20 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-589824) (-819200) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY3 t_17 t_20
private theorem c_21 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-589824) (-851968) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_17 c_20
private def t_22 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨126,4⟩ ⟨18,-39⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨112,0⟩ ⟨15,-39⟩ ⟨0,0⟩ 5) (.leaf ⟨48,0⟩ ⟨8,-19⟩ ⟨0,0⟩ 3))))) (.splitY2 (.splitX2 (.leaf ⟨154,48⟩ ⟨9,-7⟩ ⟨1,0⟩ 2) (.leaf ⟨156,56⟩ ⟨9,-5⟩ ⟨1,0⟩ 2)) (.leaf ⟨136,48⟩ ⟨7,-5⟩ ⟨1,0⟩ 4)))
private theorem c_22 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-589824) (-884736) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY3 .skip (.splitY2 .skip (.leaf ⟨16,0⟩ ⟨2,-5⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨9,-23⟩ ⟨0,0⟩ 3)) (.splitX3 (.splitY2 (.leaf ⟨124,-8⟩ ⟨9,-39⟩ ⟨0,0⟩ 3) (.leaf ⟨31,0⟩ ⟨4,-10⟩ ⟨0,0⟩ 3)) (.leaf ⟨43,0⟩ ⟨5,-12⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨18,-39⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨128,0⟩ ⟨15,-39⟩ ⟨0,0⟩ 4) (.leaf ⟨72,2⟩ ⟨14,-31⟩ ⟨0,0⟩ 5)))
private theorem c_23 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-622592) (-819200) (32768) (32768) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitY2 (.leaf ⟨128,0⟩ ⟨10,-23⟩ ⟨0,0⟩ 3) (.leaf ⟨16,0⟩ ⟨2,-5⟩ ⟨0,0⟩ 7))
private theorem c_24 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-557056) (-819200) (32768) (32768) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitX3 t_23 t_24
private theorem c_25 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-589824) (-819200) (65536) (32768) t_25 = true := combine_splitX3 (by decide) c_23 c_24
private def t_26 : TwoVarTree := .splitY3 t_22 t_25
private theorem c_26 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-589824) (-851968) (65536) (65536) t_26 = true := combine_splitY3 (by decide) c_22 c_25
private def t_27 : TwoVarTree := .splitX2 t_21 t_26
private theorem c_27 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-589824) (-851968) (65536) (65536) t_27 = true := combine_splitX2 (by decide) c_21 c_26
private def t_28 : TwoVarTree := (.splitY3 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨64,0⟩ ⟨5,-20⟩ ⟨0,0⟩ 3) (.leaf ⟨144,-32⟩ ⟨1,-66⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨120,20⟩ ⟨15,-64⟩ ⟨0,0⟩ 8) (.leaf ⟨112,0⟩ ⟨17,-62⟩ ⟨0,0⟩ 4))))))
private theorem c_28 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-622592) (-884736) (32768) (32768) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitY2 (.leaf ⟨218,-50⟩ ⟨1,-3⟩ ⟨1,-1⟩ 3) (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨142,0⟩ ⟨14,-65⟩ ⟨0,0⟩ 7) (.leaf ⟨218,-50⟩ ⟨1,-3⟩ ⟨1,-1⟩ 2)) (.leaf ⟨200,-56⟩ ⟨0,-9⟩ ⟨1,-1⟩ 3)) (.leaf ⟨-38,173⟩ ⟨96,32⟩ ⟨0,0⟩ 6)))
private theorem c_29 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-557056) (-884736) (32768) (32768) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX3 t_28 t_29
private theorem c_30 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-589824) (-884736) (65536) (32768) t_30 = true := combine_splitX3 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitY3 (.leaf ⟨64,0⟩ ⟨5,-20⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨64,0⟩ ⟨5,-20⟩ ⟨0,0⟩ 5) (.leaf ⟨106,14⟩ ⟨11,-42⟩ ⟨0,0⟩ 2)))
private theorem c_31 : checkTwoVarTree false (540672) (868352) (16384) (16384) (-622592) (-819200) (32768) (32768) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨36,2⟩ ⟨5,-16⟩ ⟨0,0⟩ 6)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨118,-12⟩ 5) (.splitY2 (.leaf ⟨140,-20⟩ ⟨1,-66⟩ ⟨0,0⟩ 3) (.leaf ⟨128,8⟩ ⟨19,-63⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨108,-14⟩ ⟨1,-50⟩ ⟨0,0⟩ 3) (.leaf ⟨134,2⟩ ⟨19,-64⟩ ⟨0,0⟩ 3)))) (.splitY2 (.leaf ⟨32,0⟩ ⟨4,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨140,0⟩ ⟨19,-64⟩ ⟨0,0⟩ 3)))
private theorem c_32 : checkTwoVarTree false (573440) (868352) (16384) (16384) (-622592) (-835584) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := (.splitX3 (.splitY2 (.leaf ⟨140,-28⟩ ⟨3,-66⟩ ⟨0,0⟩ 3) (.leaf ⟨128,2⟩ ⟨19,-63⟩ ⟨0,0⟩ 3)) (.leaf ⟨94,2⟩ ⟨12,-41⟩ ⟨0,0⟩ 2))
private theorem c_33 : checkTwoVarTree false (573440) (868352) (16384) (16384) (-622592) (-802816) (32768) (16384) t_33 = true := by decide +kernel
private def t_34 : TwoVarTree := .splitY3 t_32 t_33
private theorem c_34 : checkTwoVarTree false (573440) (868352) (16384) (16384) (-622592) (-819200) (32768) (32768) t_34 = true := combine_splitY3 (by decide) c_32 c_33
private def t_35 : TwoVarTree := .splitX2 t_31 t_34
private theorem c_35 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-622592) (-819200) (32768) (32768) t_35 = true := combine_splitX2 (by decide) c_31 c_34
private def t_36 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.leaf ⟨128,0⟩ ⟨15,-64⟩ ⟨0,0⟩ 7) (.splitY2 (.leaf ⟨136,6⟩ ⟨15,-65⟩ ⟨0,0⟩ 3) (.leaf ⟨112,2⟩ ⟨14,-63⟩ ⟨0,0⟩ 3))) (.leaf ⟨55,210⟩ ⟨128,0⟩ ⟨0,-1⟩ 6)) (.leaf ⟨64,0⟩ ⟨9,-31⟩ ⟨0,0⟩ 3))
private theorem c_36 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-622592) (-819200) (32768) (32768) t_36 = true := by decide +kernel
private def t_37 : TwoVarTree := .splitY2 t_35 t_36
private theorem c_37 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-622592) (-819200) (32768) (32768) t_37 = true := combine_splitY2 (by decide) c_35 c_36
private def t_38 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨132,2⟩ ⟨12,-47⟩ ⟨0,0⟩ 4) (.leaf ⟨48,3⟩ ⟨6,-20⟩ ⟨0,0⟩ 3)) (.splitX2 (.leaf ⟨21,91⟩ ⟨48,-4⟩ ⟨0,0⟩ 4) (.leaf ⟨9,53⟩ ⟨32,0⟩ ⟨0,0⟩ 3)))
private theorem c_38 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-557056) (-819200) (32768) (32768) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := .splitX3 t_37 t_38
private theorem c_39 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-589824) (-819200) (65536) (32768) t_39 = true := combine_splitX3 (by decide) c_37 c_38
private def t_40 : TwoVarTree := .splitY3 t_30 t_39
private theorem c_40 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-589824) (-851968) (65536) (65536) t_40 = true := combine_splitY3 (by decide) c_30 c_39
private def t_41 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitY2 (.splitX2 (.leaf ⟨128,10⟩ ⟨22,-63⟩ ⟨0,0⟩ 4) .skip) .skip))) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨144,0⟩ ⟨22,-63⟩ ⟨0,0⟩ 5) (.leaf ⟨54,153⟩ ⟨80,-4⟩ ⟨0,0⟩ 5)) .skip) .skip)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨23,-62⟩ ⟨0,0⟩ 6) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨136,6⟩ ⟨23,-65⟩ ⟨0,0⟩ 3) .skip) .skip)))
private theorem c_41 : checkTwoVarTree false (622592) (884736) (32768) (32768) (-589824) (-851968) (65536) (65536) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitX2 t_40 t_41
private theorem c_42 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-589824) (-851968) (65536) (65536) t_42 = true := combine_splitX2 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitY2 t_27 t_42
private theorem c_43 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-589824) (-851968) (65536) (65536) t_43 = true := combine_splitY2 (by decide) c_27 c_42
private def t_44 : TwoVarTree := .splitX3 t_16 t_43
private theorem c_44 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-655360) (-851968) (131072) (65536) t_44 = true := combine_splitX3 (by decide) c_16 c_43
private def t_45 : TwoVarTree := .splitY3 t_1 t_44
private theorem c_45 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-655360) (-917504) (131072) (131072) t_45 = true := combine_splitY3 (by decide) c_1 c_44
private def t_46 : TwoVarTree := (.splitY3 .skip (.splitX3 (.splitY3 .skip (.splitX3 .skip (.splitY2 (.splitY3 .skip (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨136,-30⟩ ⟨12,-67⟩ ⟨0,0⟩ 4) (.leaf ⟨108,-14⟩ ⟨15,-63⟩ ⟨0,0⟩ 3)) .skip) .skip)) .skip))) (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY3 .skip (.splitY2 (.leaf ⟨32,0⟩ ⟨5,-9⟩ ⟨0,0⟩ 5) .skip)) (.splitY2 (.leaf ⟨154,32⟩ ⟨18,-20⟩ ⟨1,0⟩ 4) .skip)) (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨116,8⟩ ⟨22,-49⟩ ⟨0,0⟩ 4) (.leaf ⟨15,-2⟩ ⟨2,-8⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.leaf ⟨128,0⟩ ⟨21,-38⟩ ⟨0,0⟩ 3) .skip))) .skip) .skip)))
private theorem c_46 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-655360) (-917504) (131072) (131072) t_46 = true := by decide +kernel
private def t_47 : TwoVarTree := .splitX2 t_45 t_46
private theorem c_47 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-655360) (-917504) (131072) (131072) t_47 = true := combine_splitX2 (by decide) c_45 c_46
private def t_48 : TwoVarTree := .skip
private theorem c_48 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-655360) (-917504) (131072) (131072) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := .splitY2 t_47 t_48
private theorem c_49 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-655360) (-917504) (131072) (131072) t_49 = true := combine_splitY2 (by decide) c_47 c_48
private def t_50 : TwoVarTree := .splitX3 t_0 t_49
private theorem c_50 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-786432) (-917504) (262144) (131072) t_50 = true := combine_splitX3 (by decide) c_0 c_49
private def t_51 : TwoVarTree := .skip
private theorem c_51 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-983040) (-720896) (65536) (65536) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := .skip
private theorem c_52 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-851968) (-753664) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.leafQ3 4)))) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 .skip (.leafQ3 4)))) (.splitY2 (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 .skip (.leafQ3 4))) (.splitX2 (.splitX3 .skip (.leafQ3 3)) (.splitX3 .skip (.leafQ3 3))))))
private theorem c_53 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-851968) (-688128) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 .skip (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨88,-16⟩ 4))) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 .skip (.splitY3 (.leafQ3 4) (.leafQ3 4))) .skip) .skip)))
private theorem c_54 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-851968) (-688128) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-851968) (-688128) (65536) (32768) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY3 t_52 t_55
private theorem c_56 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-851968) (-720896) (65536) (65536) t_56 = true := combine_splitY3 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .skip
private theorem c_57 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-851968) (-720896) (65536) (65536) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := .splitY2 t_56 t_57
private theorem c_58 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-851968) (-720896) (65536) (65536) t_58 = true := combine_splitY2 (by decide) c_56 c_57
private def t_59 : TwoVarTree := .splitX3 t_51 t_58
private theorem c_59 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-917504) (-720896) (131072) (65536) t_59 = true := combine_splitX3 (by decide) c_51 c_58
private def t_60 : TwoVarTree := .skip
private theorem c_60 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-983040) (-589824) (65536) (65536) t_60 = true := by decide +kernel
private def t_61 : TwoVarTree := (.splitY3 .skip (.splitY2 (.leafQ3 5) (.leafQ3 3)))
private theorem c_61 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-884736) (-622592) (32768) (32768) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 4))) (.splitX2 (.leafQ3 6) (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_62 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-819200) (-638976) (32768) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 3))))
private theorem c_63 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-819200) (-606208) (32768) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitY3 t_62 t_63
private theorem c_64 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-819200) (-622592) (32768) (32768) t_64 = true := combine_splitY3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX3 t_61 t_64
private theorem c_65 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-851968) (-622592) (65536) (32768) t_65 = true := combine_splitX3 (by decide) c_61 c_64
private def t_66 : TwoVarTree := (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leafQ3 4) .skip) .skip)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 5)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) .skip) .skip)))
private theorem c_66 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-851968) (-622592) (65536) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := .splitX2 t_65 t_66
private theorem c_67 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-851968) (-622592) (65536) (32768) t_67 = true := combine_splitX2 (by decide) c_65 c_66
private def t_68 : TwoVarTree := .skip
private theorem c_68 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-851968) (-622592) (65536) (32768) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := .splitY2 t_67 t_68
private theorem c_69 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-851968) (-622592) (65536) (32768) t_69 = true := combine_splitY2 (by decide) c_67 c_68
private def t_70 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 5))
private theorem c_70 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-884736) (-557056) (32768) (32768) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 4) (.splitX3 (.leafQ3 2) (.leafQ3 3))) (.splitX2 (.leafQ3 3) (.leafQ3 5)))
private theorem c_71 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-819200) (-573440) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 5)) (.splitX2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_72 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-819200) (-540672) (32768) (16384) t_72 = true := by decide +kernel
private def t_73 : TwoVarTree := .splitY3 t_71 t_72
private theorem c_73 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-819200) (-557056) (32768) (32768) t_73 = true := combine_splitY3 (by decide) c_71 c_72
private def t_74 : TwoVarTree := .splitX3 t_70 t_73
private theorem c_74 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-851968) (-557056) (65536) (32768) t_74 = true := combine_splitX3 (by decide) c_70 c_73
private def t_75 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) .skip) .skip) (.splitY2 (.leafQ3 7) .skip)) (.splitY3 (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) .skip) .skip) (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leaf ⟨56,123⟩ ⟨128,8⟩ ⟨0,0⟩ 3)) .skip) .skip)))
private theorem c_75 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-851968) (-557056) (65536) (32768) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitX2 t_74 t_75
private theorem c_76 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-851968) (-557056) (65536) (32768) t_76 = true := combine_splitX2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .skip
private theorem c_77 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-851968) (-557056) (65536) (32768) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitY2 t_76 t_77
private theorem c_78 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-851968) (-557056) (65536) (32768) t_78 = true := combine_splitY2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY3 t_69 t_78
private theorem c_79 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-851968) (-589824) (65536) (65536) t_79 = true := combine_splitY3 (by decide) c_69 c_78
private def t_80 : TwoVarTree := .splitX3 t_60 t_79
private theorem c_80 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-917504) (-589824) (131072) (65536) t_80 = true := combine_splitX3 (by decide) c_60 c_79
private def t_81 : TwoVarTree := .splitY3 t_59 t_80
private theorem c_81 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-917504) (-655360) (131072) (131072) t_81 = true := combine_splitY3 (by decide) c_59 c_80
private def t_82 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 .skip (.splitY3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨48,2⟩ ⟨9,-19⟩ ⟨0,0⟩ 7)) (.splitX2 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,-8⟩ 5) (.leaf ⟨104,-10⟩ ⟨5,-65⟩ ⟨0,0⟩ 4)))))) (.splitX2 (.splitX3 .skip (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨108,38⟩ 5) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨96,42⟩ 7)) (.splitX2 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨108,24⟩ 4) (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨96,34⟩ 5))))) (.splitX3 .skip (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,-8⟩ 4) .skip) .skip)))))
private theorem c_82 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-770048) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := (.splitX3 .skip (.splitY3 (.splitY2 .skip (.splitX2 .skip (.splitX3 .skip (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,0⟩ 3)))) (.splitY2 .skip (.splitX2 .skip (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,2⟩ 3) (.leafQ3 4))))))
private theorem c_83 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-753664) (-737280) (32768) (16384) t_83 = true := by decide +kernel
private def t_84 : TwoVarTree := (.splitY3 .skip (.splitY2 (.splitX2 .skip (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨106,10⟩ 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨100,48⟩ 4) (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨104,0⟩ 3))))
private theorem c_84 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-770048) (-737280) (16384) (16384) t_84 = true := by decide +kernel
private def t_85 : TwoVarTree := (.splitY2 (.splitX2 .skip (.leaf ⟨144,-8⟩ ⟨10,-69⟩ ⟨0,0⟩ 6)) (.splitX2 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨112,2⟩ 2) (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨120,-8⟩ 5)) (.leaf ⟨104,-16⟩ ⟨5,-65⟩ ⟨0,0⟩ 4)))
private theorem c_85 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-737280) (-745472) (16384) (8192) t_85 = true := by decide +kernel
private def t_86 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨16,-39⟩ ⟨0,0⟩ 4) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨112,24⟩ 6) (.leaf ⟨46,2⟩ ⟨9,-19⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨124,-2⟩ 3) (.leaf ⟨140,0⟩ ⟨25,-64⟩ ⟨0,0⟩ 4)) (.leaf ⟨134,-24⟩ ⟨9,-83⟩ ⟨0,0⟩ 4)))
private theorem c_86 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-737280) (-729088) (16384) (8192) t_86 = true := by decide +kernel
private def t_87 : TwoVarTree := .splitY3 t_85 t_86
private theorem c_87 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-737280) (-737280) (16384) (16384) t_87 = true := combine_splitY3 (by decide) c_85 c_86
private def t_88 : TwoVarTree := .splitX3 t_84 t_87
private theorem c_88 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-753664) (-737280) (32768) (16384) t_88 = true := combine_splitX3 (by decide) c_84 c_87
private def t_89 : TwoVarTree := .splitX2 t_83 t_88
private theorem c_89 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-753664) (-737280) (32768) (16384) t_89 = true := combine_splitX2 (by decide) c_83 c_88
private def t_90 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leafQ3 4)) (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 6)) (.leafQ3 6)) (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 4)) (.leafQ3 5))))
private theorem c_90 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-753664) (-737280) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX3 (.splitY3 .skip (.leafQ3 6)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨72,10⟩ ⟨17,-46⟩ ⟨0,0⟩ 4) .skip) .skip) (.splitY2 (.splitX2 (.leaf ⟨144,18⟩ ⟨35,-92⟩ ⟨0,0⟩ 4) .skip) .skip)))
private theorem c_91 : checkTwoVarTree false (622592) (884736) (32768) (32768) (-753664) (-737280) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitX2 t_90 t_91
private theorem c_92 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-753664) (-737280) (32768) (16384) t_92 = true := combine_splitX2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := .splitY2 t_89 t_92
private theorem c_93 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-737280) (32768) (16384) t_93 = true := combine_splitY2 (by decide) c_89 c_92
private def t_94 : TwoVarTree := .splitY3 t_82 t_93
private theorem c_94 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-753664) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_82 c_93
private def t_95 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨13,-40⟩ ⟨0,0⟩ 3))) (.splitY2 .skip (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨13,-39⟩ ⟨0,0⟩ 5)))) (.splitY2 (.splitX2 .skip (.leaf ⟨128,0⟩ ⟨8,-23⟩ ⟨0,0⟩ 3)) (.splitX2 (.splitY2 (.leaf ⟨24,0⟩ ⟨2,-7⟩ ⟨0,0⟩ 5) (.leaf ⟨180,-14⟩ ⟨0,0⟩ ⟨1,-1⟩ 3)) (.leaf ⟨128,0⟩ ⟨13,-40⟩ ⟨0,0⟩ 3))))
private theorem c_95 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-688128) (-770048) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨7,-24⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨8,-23⟩ ⟨0,0⟩ 5)) (.splitX2 (.splitX3 (.splitY3 (.splitX3 .skip (.leaf ⟨128,0⟩ ⟨12,-43⟩ ⟨0,0⟩ 4)) (.leaf ⟨124,0⟩ ⟨12,-43⟩ ⟨0,0⟩ 4)) (.leaf ⟨122,-8⟩ ⟨7,-41⟩ ⟨0,0⟩ 3)) (.leaf ⟨64,0⟩ ⟨7,-20⟩ ⟨0,0⟩ 3)))
private theorem c_96 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-688128) (-737280) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-688128) (-753664) (32768) (32768) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY3 .skip (.splitX3 .skip (.leaf ⟨120,6⟩ ⟨17,-40⟩ ⟨0,0⟩ 5))) (.splitY2 (.leaf ⟨132,-62⟩ ⟨-6,-49⟩ ⟨0,0⟩ 3) (.leaf ⟨58,1⟩ ⟨8,-20⟩ ⟨0,0⟩ 3))) (.leaf ⟨128,0⟩ ⟨17,-40⟩ ⟨0,0⟩ 7)) (.leaf ⟨64,0⟩ ⟨9,-19⟩ ⟨0,0⟩ 4))
private theorem c_98 : checkTwoVarTree false (622592) (802816) (32768) (16384) (-688128) (-753664) (32768) (32768) t_98 = true := by decide +kernel
private def t_99 : TwoVarTree := (.splitY3 (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,-4⟩ 3) (.leaf ⟨140,-28⟩ ⟨6,-67⟩ ⟨0,0⟩ 7)) (.splitX3 (.splitY3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨122,-18⟩ 4) (.leaf ⟨138,12⟩ ⟨25,-63⟩ ⟨0,0⟩ 8)) (.leaf ⟨64,-22⟩ ⟨-5,-34⟩ ⟨0,0⟩ 4))) (.leaf ⟨68,-28⟩ ⟨-5,-34⟩ ⟨0,0⟩ 4)) (.splitX3 (.leaf ⟨142,4⟩ ⟨25,-64⟩ ⟨0,0⟩ 5) (.leaf ⟨124,-2⟩ ⟨16,-57⟩ ⟨0,0⟩ 2)))
private theorem c_99 : checkTwoVarTree false (606208) (835584) (16384) (16384) (-688128) (-753664) (32768) (32768) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.leaf ⟨112,-20⟩ ⟨6,-65⟩ ⟨0,0⟩ 8)
private theorem c_100 : checkTwoVarTree false (638976) (835584) (16384) (16384) (-688128) (-753664) (32768) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitX2 t_99 t_100
private theorem c_101 : checkTwoVarTree false (622592) (835584) (32768) (16384) (-688128) (-753664) (32768) (32768) t_101 = true := combine_splitX2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY2 t_98 t_101
private theorem c_102 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-688128) (-753664) (32768) (32768) t_102 = true := combine_splitY2 (by decide) c_98 c_101
private def t_103 : TwoVarTree := .splitX2 t_97 t_102
private theorem c_103 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-688128) (-753664) (32768) (32768) t_103 = true := combine_splitX2 (by decide) c_97 c_102
private def t_104 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,0⟩ ⟨104,34⟩ 3) (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨108,16⟩ 3)) (.splitX3 (.leaf ⟨-1,-1⟩ ⟨-1,1⟩ ⟨108,-18⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨126,16⟩ 3) (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨122,20⟩ 4))))
private theorem c_104 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-704512) (-778240) (16384) (8192) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨104,-26⟩ 3) (.leaf ⟨0,-1⟩ ⟨-1,1⟩ ⟨102,0⟩ 6)) (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨126,-22⟩ 5) (.leaf ⟨32,0⟩ ⟨5,-16⟩ ⟨0,0⟩ 5)))
private theorem c_105 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-704512) (-761856) (16384) (8192) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY3 t_104 t_105
private theorem c_106 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-704512) (-770048) (16384) (16384) t_106 = true := combine_splitY3 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitX2 (.leaf ⟨64,0⟩ ⟨5,-20⟩ ⟨0,0⟩ 4) (.leaf ⟨64,5⟩ ⟨10,-32⟩ ⟨0,0⟩ 7))
private theorem c_107 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-671744) (-770048) (16384) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitX3 t_106 t_107
private theorem c_108 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-688128) (-770048) (32768) (16384) t_108 = true := combine_splitX3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitX3 (.leaf ⟨0,0⟩ ⟨-1,1⟩ ⟨128,12⟩ 6) (.leaf ⟨120,4⟩ ⟨10,-57⟩ ⟨0,0⟩ 3)) (.leaf ⟨144,10⟩ ⟨17,-68⟩ ⟨0,0⟩ 3)) (.leaf ⟨96,4⟩ ⟨11,-42⟩ ⟨0,0⟩ 2)) (.splitX3 (.leaf ⟨31,0⟩ ⟨5,-16⟩ ⟨0,0⟩ 7) (.leaf ⟨7,92⟩ ⟨48,8⟩ ⟨0,0⟩ 2)))
private theorem c_109 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-688128) (-737280) (32768) (16384) t_109 = true := by decide +kernel
private def t_110 : TwoVarTree := .splitY3 t_108 t_109
private theorem c_110 : checkTwoVarTree false (557056) (868352) (32768) (16384) (-688128) (-753664) (32768) (32768) t_110 = true := combine_splitY3 (by decide) c_108 c_109
private def t_111 : TwoVarTree := (.splitX2 (.splitY3 (.leaf ⟨128,0⟩ ⟨15,-62⟩ ⟨0,0⟩ 4) (.leaf ⟨128,0⟩ ⟨15,-63⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.leaf ⟨132,10⟩ ⟨27,-92⟩ ⟨0,0⟩ 5) (.leaf ⟨55,214⟩ ⟨160,8⟩ ⟨0,-1⟩ 3)) (.leaf ⟨33,146⟩ ⟨112,-2⟩ ⟨0,0⟩ 4)))
private theorem c_111 : checkTwoVarTree false (557056) (901120) (32768) (16384) (-688128) (-753664) (32768) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree false (557056) (884736) (32768) (32768) (-688128) (-753664) (32768) (32768) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨23,-61⟩ ⟨0,0⟩ 3) .skip) .skip)
private theorem c_113 : checkTwoVarTree false (622592) (884736) (32768) (32768) (-688128) (-753664) (32768) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := .splitX2 t_112 t_113
private theorem c_114 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-688128) (-753664) (32768) (32768) t_114 = true := combine_splitX2 (by decide) c_112 c_113
private def t_115 : TwoVarTree := .splitY2 t_103 t_114
private theorem c_115 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-688128) (-753664) (32768) (32768) t_115 = true := combine_splitY2 (by decide) c_103 c_114
private def t_116 : TwoVarTree := .splitX3 t_94 t_115
private theorem c_116 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-720896) (-753664) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_94 c_115
private def t_117 : TwoVarTree := (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 4)) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 .skip (.leaf ⟨142,0⟩ ⟨15,-43⟩ ⟨0,0⟩ 3))) (.splitX2 (.leafQ3 4) (.leafQ3 5))) (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.leafQ3 5))))
private theorem c_117 : checkTwoVarTree false (557056) (819200) (32768) (32768) (-753664) (-704512) (32768) (16384) t_117 = true := by decide +kernel
private def t_118 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 5)) (.leafQ3 5)) (.splitY2 (.leafQ3 5) (.leafQ3 4)))
private theorem c_118 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-770048) (-704512) (16384) (16384) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨128,0⟩ ⟨17,-40⟩ ⟨0,0⟩ 3) (.leaf ⟨68,-30⟩ ⟨-1,-35⟩ ⟨0,0⟩ 4)) (.splitX2 (.leaf ⟨136,0⟩ ⟨25,-64⟩ ⟨0,0⟩ 5) (.leaf ⟨80,-18⟩ ⟨5,-50⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨64,0⟩ ⟨9,-20⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨134,0⟩ ⟨25,-65⟩ ⟨0,0⟩ 3) (.leaf ⟨106,14⟩ ⟨28,-63⟩ ⟨0,0⟩ 2))))
private theorem c_119 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-737280) (-704512) (16384) (16384) t_119 = true := by decide +kernel
private def t_120 : TwoVarTree := .splitX3 t_118 t_119
private theorem c_120 : checkTwoVarTree false (622592) (819200) (32768) (32768) (-753664) (-704512) (32768) (16384) t_120 = true := combine_splitX3 (by decide) c_118 c_119
private def t_121 : TwoVarTree := .splitX2 t_117 t_120
private theorem c_121 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-753664) (-704512) (32768) (16384) t_121 = true := combine_splitX2 (by decide) c_117 c_120
private def t_122 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 4)) (.leafQ3 5))) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 4)) (.splitY2 (.splitX2 (.leaf ⟨144,10⟩ ⟨35,-93⟩ ⟨0,0⟩ 3) .skip) .skip)))
private theorem c_122 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-753664) (-704512) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY2 t_121 t_122
private theorem c_123 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-704512) (32768) (16384) t_123 = true := combine_splitY2 (by decide) c_121 c_122
private def t_124 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 5) (.splitY3 (.splitY2 (.leafQ3 6) (.leafQ3 4)) (.leafQ3 5))) (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 4)) (.splitY2 (.leaf ⟨128,0⟩ ⟨18,-41⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨27,-66⟩ ⟨0,0⟩ 5))))
private theorem c_124 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-753664) (-671744) (32768) (16384) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.splitY3 (.leafQ3 4) (.leafQ3 4))) (.splitX3 (.leafQ3 7) (.splitY2 (.leaf ⟨57,134⟩ ⟨112,-8⟩ ⟨0,0⟩ 4) .skip)))
private theorem c_125 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-753664) (-671744) (32768) (16384) t_125 = true := by decide +kernel
private def t_126 : TwoVarTree := .splitY2 t_124 t_125
private theorem c_126 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-671744) (32768) (16384) t_126 = true := combine_splitY2 (by decide) c_124 c_125
private def t_127 : TwoVarTree := .splitY3 t_123 t_126
private theorem c_127 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-688128) (32768) (32768) t_127 = true := combine_splitY3 (by decide) c_123 c_126
private def t_128 : TwoVarTree := (.splitX2 (.splitY2 (.leaf ⟨128,0⟩ ⟨8,-25⟩ ⟨0,0⟩ 3) (.splitX2 (.leaf ⟨140,4⟩ ⟨14,-49⟩ ⟨0,0⟩ 3) (.leaf ⟨112,12⟩ ⟨16,-47⟩ ⟨0,0⟩ 3))) (.splitY2 (.leaf ⟨128,0⟩ ⟨18,-41⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨70,4⟩ ⟨13,-34⟩ ⟨0,0⟩ 3) (.leaf ⟨114,12⟩ ⟨29,-65⟩ ⟨0,0⟩ 2))))
private theorem c_128 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-688128) (-688128) (32768) (32768) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 (.leaf ⟨96,8⟩ ⟨12,-47⟩ ⟨0,0⟩ 3) (.leaf ⟨25,160⟩ ⟨96,0⟩ ⟨0,0⟩ 2)) (.splitX2 (.leaf ⟨104,4⟩ ⟨16,-67⟩ ⟨0,0⟩ 3) (.leaf ⟨29,78⟩ ⟨64,-4⟩ ⟨0,0⟩ 2))) (.splitY2 (.leaf ⟨72,6⟩ ⟨19,-49⟩ ⟨0,0⟩ 5) .skip))
private theorem c_129 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-688128) (-688128) (32768) (32768) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-688128) (-688128) (32768) (32768) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := .splitX3 t_127 t_130
private theorem c_131 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-720896) (-688128) (65536) (32768) t_131 = true := combine_splitX3 (by decide) c_127 c_130
private def t_132 : TwoVarTree := .splitY3 t_116 t_131
private theorem c_132 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-720896) (-720896) (65536) (65536) t_132 = true := combine_splitY3 (by decide) c_116 c_131
private def t_133 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨8,-25⟩ ⟨0,0⟩ 3) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 6)) (.leaf ⟨214,16⟩ ⟨0,0⟩ ⟨1,0⟩ 2)) (.leaf ⟨38,0⟩ ⟨3,-9⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.leaf ⟨16,0⟩ ⟨2,-5⟩ ⟨0,0⟩ 2)) (.leaf ⟨80,4⟩ ⟨10,-25⟩ ⟨0,0⟩ 2)) (.leaf ⟨130,0⟩ ⟨19,-45⟩ ⟨0,0⟩ 3)))
private theorem c_133 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-589824) (-720896) (65536) (65536) t_133 = true := by decide +kernel
private def t_134 : TwoVarTree := (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨64,0⟩ ⟨6,-21⟩ ⟨0,0⟩ 3) (.leaf ⟨128,0⟩ ⟨17,-67⟩ ⟨0,0⟩ 5)) (.leaf ⟨122,0⟩ ⟨13,-51⟩ ⟨0,0⟩ 3)) (.leaf ⟨53,157⟩ ⟨80,-8⟩ ⟨0,0⟩ 3)) (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨112,4⟩ ⟨25,-65⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨24,0⟩ ⟨5,-14⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨26,-71⟩ ⟨0,0⟩ 2)))
private theorem c_134 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-589824) (-720896) (65536) (65536) t_134 = true := by decide +kernel
private def t_135 : TwoVarTree := .splitY2 t_133 t_134
private theorem c_135 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-589824) (-720896) (65536) (65536) t_135 = true := combine_splitY2 (by decide) c_133 c_134
private def t_136 : TwoVarTree := .splitX3 t_132 t_135
private theorem c_136 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-655360) (-720896) (131072) (65536) t_136 = true := combine_splitX3 (by decide) c_132 c_135
private def t_137 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.splitY2 (.leaf ⟨44,0⟩ ⟨4,-13⟩ ⟨0,0⟩ 3) (.leaf ⟨112,2⟩ ⟨14,-45⟩ ⟨0,0⟩ 3))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY2 (.leaf ⟨104,4⟩ ⟨18,-43⟩ ⟨0,0⟩ 2) (.leaf ⟨21,77⟩ ⟨48,4⟩ ⟨0,0⟩ 2))))
private theorem c_137 : checkTwoVarTree false (589824) (819200) (65536) (32768) (-753664) (-638976) (32768) (16384) t_137 = true := by decide +kernel
private def t_138 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨128,0⟩ ⟨19,-70⟩ ⟨0,0⟩ 5)) (.splitY2 (.splitX2 (.leaf ⟨32,143⟩ ⟨112,4⟩ ⟨0,0⟩ 2) .skip) .skip))
private theorem c_138 : checkTwoVarTree false (589824) (884736) (65536) (32768) (-753664) (-638976) (32768) (16384) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := .splitY2 t_137 t_138
private theorem c_139 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-638976) (32768) (16384) t_139 = true := combine_splitY2 (by decide) c_137 c_138
private def t_140 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitY2 (.leaf ⟨16,0⟩ ⟨3,-7⟩ ⟨0,0⟩ 4) (.leaf ⟨9,23⟩ ⟨16,0⟩ ⟨0,0⟩ 3))) (.splitX2 (.splitX3 (.leafQ3 3) (.leaf ⟨50,157⟩ ⟨112,-8⟩ ⟨0,0⟩ 3)) (.splitY2 (.leaf ⟨38,141⟩ ⟨128,4⟩ ⟨0,0⟩ 2) .skip)))
private theorem c_140 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-606208) (32768) (16384) t_140 = true := by decide +kernel
private def t_141 : TwoVarTree := .splitY3 t_139 t_140
private theorem c_141 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-753664) (-622592) (32768) (32768) t_141 = true := combine_splitY3 (by decide) c_139 c_140
private def t_142 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_142 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-688128) (-622592) (32768) (32768) t_142 = true := by decide +kernel
private def t_143 : TwoVarTree := .splitX3 t_141 t_142
private theorem c_143 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-720896) (-622592) (65536) (32768) t_143 = true := combine_splitX3 (by decide) c_141 c_142
private def t_144 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 4) (.splitX2 (.leaf ⟨32,0⟩ ⟨5,-18⟩ ⟨0,0⟩ 6) (.leaf ⟨32,0⟩ ⟨11,-30⟩ ⟨0,0⟩ 5)))
private theorem c_144 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-720896) (-557056) (65536) (32768) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitY3 t_143 t_144
private theorem c_145 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-720896) (-589824) (65536) (65536) t_145 = true := combine_splitY3 (by decide) c_143 c_144
private def t_146 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_146 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-589824) (-589824) (65536) (65536) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := .splitX3 t_145 t_146
private theorem c_147 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-655360) (-589824) (131072) (65536) t_147 = true := combine_splitX3 (by decide) c_145 c_146
private def t_148 : TwoVarTree := .splitY3 t_136 t_147
private theorem c_148 : checkTwoVarTree false (589824) (851968) (65536) (65536) (-655360) (-655360) (131072) (131072) t_148 = true := combine_splitY3 (by decide) c_136 c_147
private def t_149 : TwoVarTree := (.splitX3 (.splitY3 (.splitX3 .skip (.splitY3 .skip (.splitY2 (.leaf ⟨128,0⟩ ⟨13,-64⟩ ⟨0,0⟩ 5) .skip))) (.splitX3 (.splitY3 .skip (.splitY2 (.splitX2 (.leaf ⟨112,-18⟩ ⟨11,-65⟩ ⟨0,0⟩ 3) (.leaf ⟨136,-16⟩ ⟨19,-94⟩ ⟨0,0⟩ 2)) .skip)) (.splitY2 (.leaf ⟨128,0⟩ ⟨14,-63⟩ ⟨0,0⟩ 4) .skip))) (.splitY2 (.splitX2 (.leaf ⟨65,171⟩ ⟨96,0⟩ ⟨0,0⟩ 5) (.leaf ⟨102,-10⟩ ⟨16,-63⟩ ⟨0,0⟩ 3)) .skip))
private theorem c_149 : checkTwoVarTree false (688128) (819200) (32768) (32768) (-720896) (-753664) (65536) (32768) t_149 = true := by decide +kernel
private def t_150 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨54,-5⟩ ⟨6,-32⟩ ⟨0,0⟩ 5) (.leaf ⟨64,-12⟩ ⟨4,-47⟩ ⟨0,0⟩ 3)) .skip) (.splitY2 (.leaf ⟨15,38⟩ ⟨24,2⟩ ⟨0,0⟩ 4) .skip))
private theorem c_150 : checkTwoVarTree false (688128) (819200) (32768) (32768) (-720896) (-688128) (65536) (32768) t_150 = true := by decide +kernel
private def t_151 : TwoVarTree := .splitY3 t_149 t_150
private theorem c_151 : checkTwoVarTree false (688128) (819200) (32768) (32768) (-720896) (-720896) (65536) (65536) t_151 = true := combine_splitY3 (by decide) c_149 c_150
private def t_152 : TwoVarTree := .skip
private theorem c_152 : checkTwoVarTree false (753664) (819200) (32768) (32768) (-720896) (-720896) (65536) (65536) t_152 = true := by decide +kernel
private def t_153 : TwoVarTree := .splitX2 t_151 t_152
private theorem c_153 : checkTwoVarTree false (720896) (819200) (65536) (32768) (-720896) (-720896) (65536) (65536) t_153 = true := combine_splitX2 (by decide) c_151 c_152
private def t_154 : TwoVarTree := .skip
private theorem c_154 : checkTwoVarTree false (720896) (884736) (65536) (32768) (-720896) (-720896) (65536) (65536) t_154 = true := by decide +kernel
private def t_155 : TwoVarTree := .splitY2 t_153 t_154
private theorem c_155 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-720896) (-720896) (65536) (65536) t_155 = true := combine_splitY2 (by decide) c_153 c_154
private def t_156 : TwoVarTree := (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨88,167⟩ ⟨96,0⟩ ⟨0,0⟩ 4) .skip) (.leaf ⟨40,89⟩ ⟨48,0⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨36,-69⟩ ⟨0,0⟩ 2)) .skip) .skip)
private theorem c_156 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-589824) (-720896) (65536) (65536) t_156 = true := by decide +kernel
private def t_157 : TwoVarTree := .splitX3 t_155 t_156
private theorem c_157 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-655360) (-720896) (131072) (65536) t_157 = true := combine_splitX3 (by decide) c_155 c_156
private def t_158 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.splitY3 (.splitX3 (.splitY2 (.leaf ⟨55,153⟩ ⟨112,8⟩ ⟨0,0⟩ 6) .skip) (.leaf ⟨128,0⟩ ⟨35,-68⟩ ⟨0,0⟩ 2)) (.leaf ⟨128,0⟩ ⟨53,-101⟩ ⟨0,0⟩ 6)) .skip) .skip) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2))
private theorem c_158 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-655360) (-589824) (131072) (65536) t_158 = true := by decide +kernel
private def t_159 : TwoVarTree := .splitY3 t_157 t_158
private theorem c_159 : checkTwoVarTree false (720896) (851968) (65536) (65536) (-655360) (-655360) (131072) (131072) t_159 = true := combine_splitY3 (by decide) c_157 c_158
private def t_160 : TwoVarTree := .splitX2 t_148 t_159
private theorem c_160 : checkTwoVarTree false (655360) (851968) (131072) (65536) (-655360) (-655360) (131072) (131072) t_160 = true := combine_splitX2 (by decide) c_148 c_159
private def t_161 : TwoVarTree := .skip
private theorem c_161 : checkTwoVarTree false (655360) (983040) (131072) (65536) (-655360) (-655360) (131072) (131072) t_161 = true := by decide +kernel
private def t_162 : TwoVarTree := .splitY2 t_160 t_161
private theorem c_162 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-655360) (-655360) (131072) (131072) t_162 = true := combine_splitY2 (by decide) c_160 c_161
private def t_163 : TwoVarTree := .splitX3 t_81 t_162
private theorem c_163 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-786432) (-655360) (262144) (131072) t_163 = true := combine_splitX3 (by decide) c_81 c_162
private def t_164 : TwoVarTree := .splitY3 t_50 t_163
private theorem c_164 : checkTwoVarTree false (655360) (917504) (131072) (131072) (-786432) (-786432) (262144) (262144) t_164 = true := combine_splitY3 (by decide) c_50 c_163
private def t_165 : TwoVarTree := .skip
private theorem c_165 : checkTwoVarTree false (917504) (917504) (131072) (131072) (-786432) (-786432) (262144) (262144) t_165 = true := by decide +kernel
private def t_166 : TwoVarTree := .splitX2 t_164 t_165
private theorem c_166 : checkTwoVarTree false (786432) (917504) (262144) (131072) (-786432) (-786432) (262144) (262144) t_166 = true := combine_splitX2 (by decide) c_164 c_165

def s2_tree_82 : TwoVarTree := t_166
theorem s2_cert_82 : checkTwoVarTree false (786432) (917504) (262144) (131072) (-786432) (-786432) (262144) (262144) s2_tree_82 = true := c_166

end DualSmale
