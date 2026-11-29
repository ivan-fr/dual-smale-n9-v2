import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (655360) (720896) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitY2 (.leaf ⟨64,-1⟩ ⟨-1,0⟩ ⟨0,0⟩ 2) .skip) (.splitX3 (.leaf ⟨29,84⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨28,55⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨10,11⟩ ⟨1,-3⟩ ⟨212,-22⟩ 4))))) .skip)
private theorem c_1 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (557056) (688128) (32768) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨48,-119⟩ 3) (.splitY3 (.leaf ⟨16,16⟩ ⟨1,-2⟩ ⟨212,-22⟩ 4) (.leaf ⟨14,21⟩ ⟨2,-5⟩ ⟨216,16⟩ 3)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨11,13⟩ ⟨1,-1⟩ ⟨212,-18⟩ 7) .skip) (.leaf ⟨6,5⟩ ⟨0,-2⟩ ⟨82,-24⟩ 3)) (.splitY3 (.leaf ⟨8,14⟩ ⟨1,-2⟩ ⟨208,28⟩ 6) (.leaf ⟨7,10⟩ ⟨1,-2⟩ ⟨204,36⟩ 5)))) .skip))
private theorem c_2 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (622592) (688128) (32768) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := .splitX3 t_1 t_2
private theorem c_3 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (589824) (688128) (65536) (32768) t_3 = true := combine_splitX3 (by decide) c_1 c_2
private def t_4 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3) (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨32,0⟩ ⟨0,0⟩ ⟨11,-30⟩ 2))) .skip) (.leaf ⟨128,0⟩ ⟨-5,-12⟩ ⟨0,0⟩ 4)))
private theorem c_4 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (671744) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨17,-62⟩ 2) (.splitY3 (.leaf ⟨23,33⟩ ⟨0,-5⟩ ⟨218,-24⟩ 3) (.leaf ⟨6,13⟩ ⟨1,-2⟩ ⟨150,10⟩ 3))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨36,-123⟩ 2) (.splitY3 (.leaf ⟨13,19⟩ ⟨1,-3⟩ ⟨208,0⟩ 3) (.leaf ⟨14,20⟩ ⟨1,-5⟩ ⟨212,0⟩ 2))))
private theorem c_5 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (557056) (704512) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := (.splitX2 (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨33,-124⟩ 2) .skip) (.splitY3 (.leaf ⟨17,24⟩ ⟨3,-24⟩ ⟨144,0⟩ 4) (.leaf ⟨16,31⟩ ⟨7,-27⟩ ⟨212,28⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨22,57⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨12,21⟩ ⟨4,-9⟩ ⟨192,8⟩ 3)) (.splitY3 (.leaf ⟨9,13⟩ ⟨1,-5⟩ ⟨148,-4⟩ 2) (.leaf ⟨14,22⟩ ⟨3,-13⟩ ⟨204,12⟩ 3))))
private theorem c_6 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (557056) (704512) (32768) (16384) t_6 = true := by decide +kernel
private def t_7 : TwoVarTree := .splitY2 t_5 t_6
private theorem c_7 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (704512) (32768) (16384) t_7 = true := combine_splitY2 (by decide) c_5 c_6
private def t_8 : TwoVarTree := .splitY3 t_4 t_7
private theorem c_8 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (688128) (32768) (32768) t_8 = true := combine_splitY3 (by decide) c_4 c_7
private def t_9 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨27,54⟩ ⟨0,0⟩ ⟨144,-8⟩ 3) (.leaf ⟨23,39⟩ ⟨1,-11⟩ ⟨218,10⟩ 7)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨21,32⟩ ⟨0,-1⟩ ⟨176,-24⟩ 4) (.leaf ⟨21,32⟩ ⟨0,-1⟩ ⟨196,-24⟩ 5)) (.leaf ⟨21,19⟩ ⟨0,-5⟩ ⟨202,-40⟩ 3)) (.leafQ3 5)))
private theorem c_9 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (622592) (671744) (32768) (16384) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨76,0⟩ ⟨-8,-8⟩ ⟨100,-175⟩ 2) (.leaf ⟨26,31⟩ ⟨0,-8⟩ ⟨186,-24⟩ 3)) (.splitY3 (.leaf ⟨21,33⟩ ⟨0,0⟩ ⟨128,-4⟩ 7) (.leafQ3 4)))
private theorem c_10 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (622592) (671744) (32768) (16384) t_10 = true := by decide +kernel
private def t_11 : TwoVarTree := .splitX2 t_9 t_10
private theorem c_11 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (622592) (671744) (32768) (16384) t_11 = true := combine_splitX2 (by decide) c_9 c_10
private def t_12 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨27,55⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨4,9⟩ ⟨1,-2⟩ ⟨124,32⟩ 5)) (.splitY3 (.leaf ⟨21,25⟩ ⟨2,-15⟩ ⟨208,0⟩ 3) (.leafQ3 3))) (.splitX3 (.splitY3 (.leaf ⟨18,23⟩ ⟨-1,-12⟩ ⟨176,-8⟩ 3) (.leaf ⟨15,35⟩ ⟨4,-15⟩ ⟨154,18⟩ 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_12 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (622592) (671744) (32768) (16384) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (671744) (32768) (16384) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨5,14⟩ ⟨1,-2⟩ ⟨150,34⟩ 3) (.splitY2 (.leaf ⟨6,17⟩ ⟨1,-2⟩ ⟨210,48⟩ 4) (.leaf ⟨14,20⟩ ⟨2,-7⟩ ⟨218,8⟩ 2))) (.splitY3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_14 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (622592) (704512) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨7,18⟩ ⟨1,-2⟩ ⟨140,24⟩ 2) (.leaf ⟨5,8⟩ ⟨0,-2⟩ ⟨88,4⟩ 3)) (.leafQ3 5)) (.leafQ3 5))
private theorem c_15 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (622592) (704512) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitX2 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (622592) (704512) (32768) (16384) t_16 = true := combine_splitX2 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨4,9⟩ ⟨1,-2⟩ ⟨144,32⟩ 4) (.leaf ⟨11,15⟩ ⟨2,-7⟩ ⟨218,0⟩ 2)) (.leafQ3 3)) (.splitX3 (.splitY3 (.leaf ⟨9,12⟩ ⟨0,-4⟩ ⟨194,0⟩ 3) (.leaf ⟨6,10⟩ ⟨1,-1⟩ ⟨214,22⟩ 5)) (.leafQ3 3)))
private theorem c_17 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (622592) (704512) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := .splitY2 t_16 t_17
private theorem c_18 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (704512) (32768) (16384) t_18 = true := combine_splitY2 (by decide) c_16 c_17
private def t_19 : TwoVarTree := .splitY3 t_13 t_18
private theorem c_19 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (688128) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_13 c_18
private def t_20 : TwoVarTree := .splitX3 t_8 t_19
private theorem c_20 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (589824) (688128) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_8 c_19
private def t_21 : TwoVarTree := .splitX2 t_3 t_20
private theorem c_21 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (589824) (688128) (65536) (32768) t_21 = true := combine_splitX2 (by decide) c_3 c_20
private def t_22 : TwoVarTree := .skip
private theorem c_22 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (589824) (688128) (65536) (32768) t_22 = true := by decide +kernel
private def t_23 : TwoVarTree := .splitY2 t_21 t_22
private theorem c_23 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (589824) (688128) (65536) (32768) t_23 = true := combine_splitY2 (by decide) c_21 c_22
private def t_24 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨4,15⟩ ⟨0,0⟩ ⟨32,0⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨4,11⟩ ⟨3,-6⟩ ⟨204,60⟩ 2) (.leaf ⟨6,9⟩ ⟨1,-3⟩ ⟨214,0⟩ 3)) .skip)) (.splitY3 (.leaf ⟨7,9⟩ ⟨1,-3⟩ ⟨204,8⟩ 5) (.leaf ⟨7,8⟩ ⟨1,-3⟩ ⟨212,0⟩ 3)))) .skip)
private theorem c_24 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (557056) (737280) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨3,11⟩ ⟨1,-3⟩ ⟨216,40⟩ 6) .skip) (.leaf ⟨1,4⟩ ⟨1,-1⟩ ⟨107,27⟩ 3)) (.splitY3 (.leaf ⟨7,7⟩ ⟨1,-2⟩ ⟨212,-28⟩ 3) (.leaf ⟨2,5⟩ ⟨1,-2⟩ ⟨148,34⟩ 3)))) .skip)
private theorem c_25 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (557056) (770048) (32768) (16384) t_25 = true := by decide +kernel
private def t_26 : TwoVarTree := .splitY3 t_24 t_25
private theorem c_26 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (557056) (753664) (32768) (32768) t_26 = true := combine_splitY3 (by decide) c_24 c_25
private def t_27 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨15,16⟩ ⟨1,-11⟩ ⟨218,-10⟩ 3) (.leaf ⟨5,8⟩ ⟨1,-3⟩ ⟨154,20⟩ 3)) (.leafQ3 3))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip))
private theorem c_27 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (622592) (753664) (32768) (32768) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := .splitX3 t_26 t_27
private theorem c_28 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (589824) (753664) (65536) (32768) t_28 = true := combine_splitX3 (by decide) c_26 c_27
private def t_29 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨17,30⟩ ⟨4,-15⟩ ⟨214,16⟩ 4) (.leaf ⟨7,10⟩ ⟨1,-3⟩ ⟨214,-10⟩ 3)) (.splitY3 (.leaf ⟨9,8⟩ ⟨0,-2⟩ ⟨170,-40⟩ 5) (.leaf ⟨6,25⟩ ⟨4,-7⟩ ⟨214,56⟩ 3)))
private theorem c_29 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨7,15⟩ ⟨1,-3⟩ ⟨214,16⟩ 3) (.splitY2 (.splitX2 (.leaf ⟨5,19⟩ ⟨0,0⟩ ⟨64,0⟩ 6) (.leaf ⟨7,12⟩ ⟨0,-3⟩ ⟨216,-2⟩ 2)) (.leaf ⟨4,8⟩ ⟨-1,-4⟩ ⟨154,6⟩ 5))) (.splitY3 (.leaf ⟨4,4⟩ ⟨0,-1⟩ ⟨92,-16⟩ 4) (.leaf ⟨7,12⟩ ⟨0,-3⟩ ⟨218,14⟩ 3)))
private theorem c_30 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (557056) (737280) (32768) (16384) t_30 = true := by decide +kernel
private def t_31 : TwoVarTree := .splitX2 t_29 t_30
private theorem c_31 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (557056) (737280) (32768) (16384) t_31 = true := combine_splitX2 (by decide) c_29 c_30
private def t_32 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨8,23⟩ ⟨9,-23⟩ ⟨192,48⟩ 4) (.leaf ⟨7,9⟩ ⟨2,-7⟩ ⟨212,0⟩ 2)) (.splitY3 (.leaf ⟨7,6⟩ ⟨-1,-5⟩ ⟨200,-36⟩ 4) (.leaf ⟨8,13⟩ ⟨3,-7⟩ ⟨216,12⟩ 2))) (.splitX3 (.splitY3 (.leaf ⟨11,21⟩ ⟨5,-14⟩ ⟨200,28⟩ 4) (.leaf ⟨5,7⟩ ⟨0,-4⟩ ⟨208,4⟩ 3)) (.splitY3 (.leaf ⟨8,12⟩ ⟨3,-5⟩ ⟨212,40⟩ 2) (.leafQ3 3))))
private theorem c_32 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (557056) (737280) (32768) (16384) t_32 = true := by decide +kernel
private def t_33 : TwoVarTree := .splitY2 t_31 t_32
private theorem c_33 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (737280) (32768) (16384) t_33 = true := combine_splitY2 (by decide) c_31 c_32
private def t_34 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨3,9⟩ ⟨1,-2⟩ ⟨214,42⟩ 4) (.leaf ⟨12,20⟩ ⟨2,-13⟩ ⟨218,0⟩ 2)) (.leaf ⟨2,7⟩ ⟨1,-2⟩ ⟨212,52⟩ 4)) (.leafQ3 5)) (.splitX3 (.splitY3 (.leaf ⟨5,7⟩ ⟨0,-3⟩ ⟨154,10⟩ 3) (.leaf ⟨4,7⟩ ⟨0,-3⟩ ⟨214,14⟩ 3)) (.leafQ3 4)))
private theorem c_34 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (557056) (770048) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨7,11⟩ ⟨3,-9⟩ ⟨218,14⟩ 2) (.leaf ⟨2,5⟩ ⟨1,-3⟩ ⟨214,22⟩ 3)) (.leafQ3 3)) (.splitX3 (.leafQ3 6) (.leafQ3 3)))
private theorem c_35 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (557056) (770048) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (770048) (32768) (16384) t_36 = true := combine_splitY2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .splitY3 t_33 t_36
private theorem c_37 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (557056) (753664) (32768) (32768) t_37 = true := combine_splitY3 (by decide) c_33 c_36
private def t_38 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨5,13⟩ ⟨1,-2⟩ ⟨214,54⟩ 4) (.leafQ3 3)) (.leafQ3 3)) (.splitX3 (.leafQ3 6) (.leafQ3 3)))
private theorem c_38 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (622592) (737280) (32768) (16384) t_38 = true := by decide +kernel
private def t_39 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_39 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (622592) (737280) (32768) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitY2 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (737280) (32768) (16384) t_40 = true := combine_splitY2 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_41 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (770048) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := .splitY3 t_40 t_41
private theorem c_42 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (622592) (753664) (32768) (32768) t_42 = true := combine_splitY3 (by decide) c_40 c_41
private def t_43 : TwoVarTree := .splitX3 t_37 t_42
private theorem c_43 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (589824) (753664) (65536) (32768) t_43 = true := combine_splitX3 (by decide) c_37 c_42
private def t_44 : TwoVarTree := .splitX2 t_28 t_43
private theorem c_44 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (589824) (753664) (65536) (32768) t_44 = true := combine_splitX2 (by decide) c_28 c_43
private def t_45 : TwoVarTree := .skip
private theorem c_45 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (589824) (753664) (65536) (32768) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitY2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (589824) (753664) (65536) (32768) t_46 = true := combine_splitY2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY3 t_23 t_46
private theorem c_47 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (589824) (720896) (65536) (65536) t_47 = true := combine_splitY3 (by decide) c_23 c_46
private def t_48 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 2)) .skip) (.splitY2 (.leafQ3 3) .skip)))
private theorem c_48 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (720896) (688128) (65536) (32768) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_49 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (671744) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.leafQ3 6) (.leafQ3 4)))
private theorem c_50 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (704512) (32768) (16384) t_50 = true := by decide +kernel
private def t_51 : TwoVarTree := .splitY3 t_49 t_50
private theorem c_51 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (688128) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_49 c_50
private def t_52 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 5) (.leafQ3 3)) (.splitY2 (.leafQ3 3) (.leafQ3 3)))
private theorem c_52 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (753664) (688128) (32768) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := .splitX3 t_51 t_52
private theorem c_53 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (720896) (688128) (65536) (32768) t_53 = true := combine_splitX3 (by decide) c_51 c_52
private def t_54 : TwoVarTree := .splitX2 t_48 t_53
private theorem c_54 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (720896) (688128) (65536) (32768) t_54 = true := combine_splitX2 (by decide) c_48 c_53
private def t_55 : TwoVarTree := .skip
private theorem c_55 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (720896) (688128) (65536) (32768) t_55 = true := by decide +kernel
private def t_56 : TwoVarTree := .splitY2 t_54 t_55
private theorem c_56 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (720896) (688128) (65536) (32768) t_56 = true := combine_splitY2 (by decide) c_54 c_55
private def t_57 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 3)) .skip)) (.splitY3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_57 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (720896) (753664) (65536) (32768) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 4) (.leafQ3 3)) (.splitX2 (.leafQ3 3) (.leafQ3 3))) (.splitY2 (.splitX2 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 4)))
private theorem c_58 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (688128) (753664) (32768) (32768) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitY3 (.leafQ3 4) (.leafQ3 3))
private theorem c_59 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (753664) (753664) (32768) (32768) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX3 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (720896) (753664) (65536) (32768) t_60 = true := combine_splitX3 (by decide) c_58 c_59
private def t_61 : TwoVarTree := .splitX2 t_57 t_60
private theorem c_61 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (720896) (753664) (65536) (32768) t_61 = true := combine_splitX2 (by decide) c_57 c_60
private def t_62 : TwoVarTree := .skip
private theorem c_62 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (720896) (753664) (65536) (32768) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := .splitY2 t_61 t_62
private theorem c_63 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (720896) (753664) (65536) (32768) t_63 = true := combine_splitY2 (by decide) c_61 c_62
private def t_64 : TwoVarTree := .splitY3 t_56 t_63
private theorem c_64 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (720896) (720896) (65536) (65536) t_64 = true := combine_splitY3 (by decide) c_56 c_63
private def t_65 : TwoVarTree := .splitX3 t_47 t_64
private theorem c_65 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (655360) (720896) (131072) (65536) t_65 = true := combine_splitX3 (by decide) c_47 c_64
private def t_66 : TwoVarTree := .splitX2 t_0 t_65
private theorem c_66 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (655360) (720896) (131072) (65536) t_66 = true := combine_splitX2 (by decide) c_0 c_65

def s3_tree_145 : TwoVarTree := t_66
theorem s3_cert_145 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (655360) (720896) (131072) (65536) s3_tree_145 = true := c_66

end DualSmale
