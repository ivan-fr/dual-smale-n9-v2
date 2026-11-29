import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (131072) (917504) (131072) (131072) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (-753664) (819200) (32768) (32768) (65536) (851968) (65536) (65536) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1)
private theorem c_2 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (65536) (819200) (65536) (32768) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX2 (.splitY2 (.splitY3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 2) (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨44,-61⟩ ⟨144,8⟩ 4))) .skip) (.splitY3 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨5,6⟩ 3) (.splitX3 (.leaf ⟨0,0⟩ ⟨30,-53⟩ ⟨128,0⟩ 4) (.leaf ⟨0,0⟩ ⟨34,-51⟩ ⟨128,0⟩ 5))))
private theorem c_3 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (32768) (884736) (32768) (32768) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨204,-8⟩ ⟨3,4⟩ 2) (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨65,110⟩ 7)) (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 6)))
private theorem c_4 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (98304) (868352) (32768) (16384) t_4 = true := by decide +kernel
private def t_5 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨64,0⟩ ⟨33,55⟩ 3) (.splitY3 (.leaf ⟨0,0⟩ ⟨25,-55⟩ ⟨150,-24⟩ 3) (.leaf ⟨1,2⟩ ⟨12,-23⟩ ⟨208,-48⟩ 7))) (.splitX2 (.leaf ⟨0,0⟩ ⟨41,-80⟩ ⟨128,0⟩ 4) (.splitY3 (.leaf ⟨0,2⟩ ⟨15,-25⟩ ⟨78,0⟩ 4) (.leaf ⟨1,2⟩ ⟨10,-16⟩ ⟨184,-30⟩ 4))))
private theorem c_5 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (98304) (901120) (32768) (16384) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY3 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (98304) (884736) (32768) (32768) t_6 = true := combine_splitY3 (by decide) c_4 c_5
private def t_7 : TwoVarTree := .splitX3 t_3 t_6
private theorem c_7 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (65536) (884736) (65536) (32768) t_7 = true := combine_splitX3 (by decide) c_3 c_6
private def t_8 : TwoVarTree := .splitY3 t_2 t_7
private theorem c_8 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (65536) (851968) (65536) (65536) t_8 = true := combine_splitY3 (by decide) c_2 c_7
private def t_9 : TwoVarTree := .skip
private theorem c_9 : checkTwoVarTree true (-688128) (835584) (32768) (16384) (65536) (851968) (65536) (65536) t_9 = true := by decide +kernel
private def t_10 : TwoVarTree := .splitY2 t_8 t_9
private theorem c_10 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (65536) (851968) (65536) (65536) t_10 = true := combine_splitY2 (by decide) c_8 c_9
private def t_11 : TwoVarTree := .splitX2 t_1 t_10
private theorem c_11 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (65536) (851968) (65536) (65536) t_11 = true := combine_splitX2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (-753664) (819200) (32768) (32768) (196608) (851968) (65536) (65536) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := (.splitY2 (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-28⟩ ⟨2,3⟩ 4) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))) .skip)
private theorem c_13 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (196608) (819200) (65536) (32768) t_13 = true := by decide +kernel
private def t_14 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨136,0⟩ ⟨3,5⟩ 3) (.leaf ⟨0,0⟩ ⟨28,-83⟩ ⟨128,0⟩ 5)) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨3,7⟩ 5) (.splitY3 (.leaf ⟨0,0⟩ ⟨36,-83⟩ ⟨128,0⟩ 2) (.leaf ⟨0,0⟩ ⟨80,16⟩ ⟨37,184⟩ 4)))) .skip)
private theorem c_14 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (163840) (868352) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨39,-86⟩ ⟨192,0⟩ 3) (.leaf ⟨-12,6⟩ ⟨40,8⟩ ⟨81,205⟩ 6)) .skip) (.splitY2 (.leaf ⟨1,1⟩ ⟨5,-14⟩ ⟨148,-34⟩ 6) .skip)) (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨11,-28⟩ ⟨64,0⟩ 3) (.leaf ⟨1,3⟩ ⟨13,-15⟩ ⟨212,32⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨26,-57⟩ ⟨156,4⟩ 4) (.leaf ⟨2,3⟩ ⟨9,-15⟩ ⟨212,-28⟩ 2))) .skip))
private theorem c_15 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (163840) (901120) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := .splitY3 t_14 t_15
private theorem c_16 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (163840) (884736) (32768) (32768) t_16 = true := combine_splitY3 (by decide) c_14 c_15
private def t_17 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨19,-85⟩ ⟨128,0⟩ 5) (.splitY3 (.leaf ⟨-11,6⟩ ⟨24,0⟩ ⟨33,75⟩ 3) (.leaf ⟨2,3⟩ ⟨8,-14⟩ ⟨212,-16⟩ 3))) .skip) (.splitY2 (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨96,0⟩ ⟨50,171⟩ 3) (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨51,171⟩ 4)) (.splitY3 (.leaf ⟨-26,10⟩ ⟨46,4⟩ ⟨63,211⟩ 2) (.leaf ⟨2,4⟩ ⟨3,-9⟩ ⟨212,-64⟩ 3))) .skip))
private theorem c_17 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (229376) (868352) (32768) (16384) t_17 = true := by decide +kernel
private def t_18 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,3⟩ ⟨7,-11⟩ ⟨212,-8⟩ 8) .skip) (.splitY2 (.leaf ⟨1,2⟩ ⟨9,-9⟩ ⟨212,36⟩ 4) .skip)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨5,-8⟩ ⟨154,12⟩ 3) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,3⟩ ⟨2,-8⟩ ⟨214,-48⟩ 5) (.leaf ⟨1,2⟩ ⟨2,-7⟩ ⟨214,-60⟩ 5)) .skip)))
private theorem c_18 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (229376) (901120) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := .splitY3 t_17 t_18
private theorem c_19 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (229376) (884736) (32768) (32768) t_19 = true := combine_splitY3 (by decide) c_17 c_18
private def t_20 : TwoVarTree := .splitX3 t_16 t_19
private theorem c_20 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (196608) (884736) (65536) (32768) t_20 = true := combine_splitX3 (by decide) c_16 c_19
private def t_21 : TwoVarTree := .splitY3 t_13 t_20
private theorem c_21 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (196608) (851968) (65536) (65536) t_21 = true := combine_splitY3 (by decide) c_13 c_20
private def t_22 : TwoVarTree := .splitX2 t_12 t_21
private theorem c_22 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (196608) (851968) (65536) (65536) t_22 = true := combine_splitX2 (by decide) c_12 c_21
private def t_23 : TwoVarTree := .splitX3 t_11 t_22
private theorem c_23 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (131072) (851968) (131072) (65536) t_23 = true := combine_splitX3 (by decide) c_11 c_22
private def t_24 : TwoVarTree := .skip
private theorem c_24 : checkTwoVarTree true (-720896) (884736) (65536) (32768) (131072) (851968) (131072) (65536) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (131072) (851968) (131072) (65536) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2)
private theorem c_26 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (65536) (819200) (65536) (32768) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 2) (.leaf ⟨128,0⟩ ⟨-7,-11⟩ ⟨0,0⟩ 3))
private theorem c_27 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (32768) (868352) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨0,0⟩ ⟨76,-103⟩ ⟨128,0⟩ 4)) (.leafQ3 5)) (.splitY3 (.splitY2 (.leaf ⟨1,4⟩ ⟨15,-17⟩ ⟨120,-4⟩ 5) (.leaf ⟨0,0⟩ ⟨40,-49⟩ ⟨128,0⟩ 3)) (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨81,99⟩ 5))))
private theorem c_28 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (32768) (901120) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := (.splitX3 (.leafQ3 2) (.leafQ3 3))
private theorem c_29 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (32768) (901120) (32768) (16384) t_29 = true := by decide +kernel
private def t_30 : TwoVarTree := .splitX2 t_28 t_29
private theorem c_30 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (32768) (901120) (32768) (16384) t_30 = true := combine_splitX2 (by decide) c_28 c_29
private def t_31 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitY2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨9,12⟩ 4) .skip)) .skip) (.splitX3 (.leafQ3 4) (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨9,9⟩ 4)) (.leafQ3 3))))
private theorem c_31 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (32768) (901120) (32768) (16384) t_31 = true := by decide +kernel
private def t_32 : TwoVarTree := .splitY2 t_30 t_31
private theorem c_32 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (32768) (901120) (32768) (16384) t_32 = true := combine_splitY2 (by decide) c_30 c_31
private def t_33 : TwoVarTree := .splitY3 t_27 t_32
private theorem c_33 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (32768) (884736) (32768) (32768) t_33 = true := combine_splitY3 (by decide) c_27 c_32
private def t_34 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leaf ⟨1,2⟩ ⟨18,-17⟩ ⟨160,16⟩ 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨78,101⟩ 2)))) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨32,-4⟩ ⟨49,73⟩ 4) (.leaf ⟨2,7⟩ ⟨12,-16⟩ ⟨136,-16⟩ 3)) (.leaf ⟨0,0⟩ ⟨34,-51⟩ ⟨128,0⟩ 4))))
private theorem c_34 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (98304) (868352) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 4)) (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leafQ3 6)))
private theorem c_35 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (98304) (868352) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitX2 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (98304) (868352) (32768) (16384) t_36 = true := combine_splitX2 (by decide) c_34 c_35
private def t_37 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨148,0⟩ ⟨5,6⟩ 3)) .skip) (.splitY2 (.splitX3 (.splitX2 (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨9,12⟩ 3) (.leafQ3 4)) (.splitX2 (.leaf ⟨0,0⟩ ⟨160,0⟩ ⟨9,13⟩ 5) (.leafQ3 7))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨200,0⟩ ⟨10,11⟩ 3))))
private theorem c_37 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (98304) (868352) (32768) (16384) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (98304) (868352) (32768) (16384) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨10,-14⟩ ⟨124,-12⟩ 3) (.leaf ⟨1,2⟩ ⟨19,-32⟩ ⟨176,-24⟩ 4)) (.splitY2 (.leafQ3 3) (.leaf ⟨1,2⟩ ⟨21,-24⟩ ⟨176,8⟩ 3)))
private theorem c_39 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (81920) (901120) (16384) (16384) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨11,-15⟩ ⟨188,-12⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨32,0⟩ ⟨45,71⟩ 3) (.leaf ⟨1,7⟩ ⟨23,-27⟩ ⟨208,0⟩ 3))) (.splitY2 (.leaf ⟨2,3⟩ ⟨12,-19⟩ ⟨210,-26⟩ 3) (.splitX2 (.leaf ⟨1,2⟩ ⟨21,-24⟩ ⟨212,16⟩ 3) (.leafQ3 2))))
private theorem c_40 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (114688) (901120) (16384) (16384) t_40 = true := by decide +kernel
private def t_41 : TwoVarTree := .splitX3 t_39 t_40
private theorem c_41 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (98304) (901120) (32768) (16384) t_41 = true := combine_splitX3 (by decide) c_39 c_40
private def t_42 : TwoVarTree := (.splitX3 (.leafQ3 3) (.leafQ3 4))
private theorem c_42 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (98304) (901120) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (98304) (901120) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨0,0⟩ ⟨35,-50⟩ ⟨128,0⟩ 3)) (.splitY3 (.leaf ⟨0,0⟩ ⟨77,-102⟩ ⟨128,0⟩ 5) (.leaf ⟨0,0⟩ ⟨19,-25⟩ ⟨92,0⟩ 5))) .skip)
private theorem c_44 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (98304) (901120) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 3) (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨1,1⟩ 3))) (.leafQ3 4)) (.splitY3 (.splitY2 (.leafQ3 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leafQ3 2))) (.leafQ3 5)))
private theorem c_45 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (98304) (901120) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (98304) (901120) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (98304) (901120) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := .splitY3 t_38 t_47
private theorem c_48 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (98304) (884736) (32768) (32768) t_48 = true := combine_splitY3 (by decide) c_38 c_47
private def t_49 : TwoVarTree := .splitX3 t_33 t_48
private theorem c_49 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (65536) (884736) (65536) (32768) t_49 = true := combine_splitX3 (by decide) c_33 c_48
private def t_50 : TwoVarTree := .splitY3 t_26 t_49
private theorem c_50 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (65536) (851968) (65536) (65536) t_50 = true := combine_splitY3 (by decide) c_26 c_49
private def t_51 : TwoVarTree := (.splitX3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3))
private theorem c_51 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (196608) (819200) (65536) (32768) t_51 = true := by decide +kernel
private def t_52 : TwoVarTree := (.leaf ⟨128,0⟩ ⟨-6,-11⟩ ⟨0,0⟩ 4)
private theorem c_52 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (196608) (819200) (65536) (32768) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 (.splitX2 (.leaf ⟨-5,6⟩ ⟨136,-16⟩ ⟨0,0⟩ 3) (.leaf ⟨112,36⟩ ⟨-6,-9⟩ ⟨0,0⟩ 5)) (.splitY3 (.leaf ⟨38,12⟩ ⟨-2,-3⟩ ⟨0,0⟩ 3) (.splitX3 (.splitX2 (.leaf ⟨-3,6⟩ ⟨64,0⟩ ⟨0,0⟩ 7) (.splitY3 (.leaf ⟨108,32⟩ ⟨-6,-9⟩ ⟨0,0⟩ 2) (.leaf ⟨0,0⟩ ⟨18,-33⟩ ⟨128,0⟩ 8))) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-3,-64⟩ 3))))
private theorem c_53 : checkTwoVarTree true (-557056) (868352) (32768) (16384) (196608) (819200) (65536) (32768) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.leaf ⟨64,0⟩ ⟨-3,-6⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨-5,6⟩ ⟨160,-24⟩ ⟨0,0⟩ 3) (.splitY2 (.splitY3 (.leaf ⟨-5,8⟩ ⟨106,-16⟩ ⟨0,0⟩ 3) (.splitX3 (.leaf ⟨-4,7⟩ ⟨92,-16⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨61,113⟩ 3))) (.leaf ⟨-2,7⟩ ⟨64,0⟩ ⟨0,0⟩ 3))))
private theorem c_54 : checkTwoVarTree true (-557056) (901120) (32768) (16384) (196608) (819200) (65536) (32768) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitY2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (196608) (819200) (65536) (32768) t_55 = true := combine_splitY2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitX2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (196608) (819200) (65536) (32768) t_56 = true := combine_splitX2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := .splitY2 t_51 t_56
private theorem c_57 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (196608) (819200) (65536) (32768) t_57 = true := combine_splitY2 (by decide) c_51 c_56
private def t_58 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-7,-31⟩ 1) (.splitY2 (.leaf ⟨1,7⟩ ⟨15,-17⟩ ⟨200,8⟩ 4) (.splitX2 (.leaf ⟨-13,8⟩ ⟨96,0⟩ ⟨59,114⟩ 6) (.leaf ⟨2,15⟩ ⟨28,-35⟩ ⟨200,0⟩ 3)))) (.splitY3 (.splitY2 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitX2 (.leaf ⟨0,0⟩ ⟨112,0⟩ ⟨3,7⟩ 4) (.leaf ⟨0,0⟩ ⟨31,-54⟩ ⟨128,0⟩ 3))) (.leaf ⟨2,6⟩ ⟨9,-17⟩ ⟨150,-18⟩ 5)))
private theorem c_58 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (163840) (868352) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨-9,-55⟩ 2) (.leafQ3 6)))
private theorem c_59 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (163840) (868352) (32768) (16384) t_59 = true := by decide +kernel
private def t_60 : TwoVarTree := .splitX2 t_58 t_59
private theorem c_60 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (163840) (868352) (32768) (16384) t_60 = true := combine_splitX2 (by decide) c_58 c_59
private def t_61 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY2 (.splitX3 (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨9,13⟩ 3) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨67,109⟩ 3)) .skip)) .skip)
private theorem c_61 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (163840) (868352) (32768) (16384) t_61 = true := by decide +kernel
private def t_62 : TwoVarTree := (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨31,-51⟩ ⟨128,0⟩ 8) (.splitY3 (.leaf ⟨0,0⟩ ⟨21,-31⟩ ⟨128,0⟩ 3) (.leafQ3 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 4) (.leaf ⟨0,0⟩ ⟨176,0⟩ ⟨9,12⟩ 4)))
private theorem c_62 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (147456) (868352) (16384) (16384) t_62 = true := by decide +kernel
private def t_63 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨35,-51⟩ ⟨128,0⟩ 3) (.leaf ⟨2,15⟩ ⟨23,-27⟩ ⟨128,0⟩ 2)) (.leaf ⟨2,15⟩ ⟨23,-32⟩ ⟨132,0⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨192,0⟩ ⟨8,13⟩ 3) (.leaf ⟨0,0⟩ ⟨28,-53⟩ ⟨128,0⟩ 5)))
private theorem c_63 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (180224) (868352) (16384) (16384) t_63 = true := by decide +kernel
private def t_64 : TwoVarTree := .splitX3 t_62 t_63
private theorem c_64 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (163840) (868352) (32768) (16384) t_64 = true := combine_splitX3 (by decide) c_62 c_63
private def t_65 : TwoVarTree := .splitX2 t_61 t_64
private theorem c_65 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (163840) (868352) (32768) (16384) t_65 = true := combine_splitX2 (by decide) c_61 c_64
private def t_66 : TwoVarTree := .splitY2 t_60 t_65
private theorem c_66 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (163840) (868352) (32768) (16384) t_66 = true := combine_splitY2 (by decide) c_60 c_65
private def t_67 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,5⟩ ⟨10,-16⟩ ⟨150,-12⟩ 7) (.leaf ⟨1,2⟩ ⟨7,-14⟩ ⟨176,-34⟩ 6)) (.splitY3 (.leaf ⟨1,7⟩ ⟨11,-16⟩ ⟨214,-12⟩ 5) (.leaf ⟨2,4⟩ ⟨11,-16⟩ ⟨214,-12⟩ 4))) (.splitX3 (.leafQ3 5) (.leafQ3 5)))
private theorem c_67 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (163840) (901120) (32768) (16384) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨-12,10⟩ ⟨72,0⟩ ⟨70,107⟩ 6) (.leaf ⟨-9,5⟩ ⟨50,12⟩ ⟨76,185⟩ 3)) .skip) (.splitY2 (.splitY3 (.leaf ⟨2,15⟩ ⟨34,-49⟩ ⟨204,0⟩ 3) (.splitX2 .skip (.leaf ⟨2,7⟩ ⟨14,-25⟩ ⟨176,-32⟩ 2))) .skip))
private theorem c_68 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (163840) (901120) (32768) (16384) t_68 = true := by decide +kernel
private def t_69 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨0,6⟩ ⟨26,-29⟩ ⟨136,4⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨0,8⟩ ⟨32,-31⟩ ⟨180,28⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 5))))
private theorem c_69 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (163840) (901120) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := .splitX2 t_68 t_69
private theorem c_70 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (163840) (901120) (32768) (16384) t_70 = true := combine_splitX2 (by decide) c_68 c_69
private def t_71 : TwoVarTree := .splitY2 t_67 t_70
private theorem c_71 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (163840) (901120) (32768) (16384) t_71 = true := combine_splitY2 (by decide) c_67 c_70
private def t_72 : TwoVarTree := .splitY3 t_66 t_71
private theorem c_72 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (163840) (884736) (32768) (32768) t_72 = true := combine_splitY3 (by decide) c_66 c_71
private def t_73 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨2,9⟩ ⟨7,-14⟩ ⟨154,-22⟩ 3) (.leaf ⟨2,9⟩ ⟨5,-9⟩ ⟨208,-36⟩ 3)) (.leaf ⟨1,15⟩ ⟨21,-33⟩ ⟨200,0⟩ 3)) (.leaf ⟨1,4⟩ ⟨8,-11⟩ ⟨200,-8⟩ 5)) (.splitY3 (.leaf ⟨3,9⟩ ⟨8,-15⟩ ⟨200,-28⟩ 4) (.splitY2 (.leaf ⟨2,3⟩ ⟨1,-8⟩ ⟨204,-82⟩ 4) (.leaf ⟨3,11⟩ ⟨12,-23⟩ ⟨212,-10⟩ 2))))
private theorem c_73 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (229376) (868352) (32768) (16384) t_73 = true := by decide +kernel
private def t_74 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leaf ⟨1,11⟩ ⟨10,-15⟩ ⟨178,-18⟩ 3)) (.leafQ3 5)) (.splitY3 (.leaf ⟨1,17⟩ ⟨7,-12⟩ ⟨212,-32⟩ 4) (.leafQ3 4)))
private theorem c_74 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (229376) (868352) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := .splitX2 t_73 t_74
private theorem c_75 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (229376) (868352) (32768) (16384) t_75 = true := combine_splitX2 (by decide) c_73 c_74
private def t_76 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨3,15⟩ ⟨25,-38⟩ ⟨176,0⟩ 3)) (.splitY3 (.leaf ⟨-26,19⟩ ⟨104,0⟩ ⟨52,117⟩ 5) (.leaf ⟨2,6⟩ ⟨13,-24⟩ ⟨144,-2⟩ 3))) .skip)
private theorem c_76 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (229376) (868352) (32768) (16384) t_76 = true := by decide +kernel
private def t_77 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.leaf ⟨3,15⟩ ⟨18,-31⟩ ⟨176,-18⟩ 3) (.leaf ⟨0,4⟩ ⟨11,-13⟩ ⟨192,0⟩ 5)) (.splitX2 (.leaf ⟨-26,25⟩ ⟨128,2⟩ ⟨60,97⟩ 2) (.leaf ⟨-36,37⟩ ⟨116,-8⟩ ⟨114,139⟩ 4))) (.splitY3 (.splitY2 (.leaf ⟨3,13⟩ ⟨17,-26⟩ ⟨184,0⟩ 3) (.leaf ⟨-55,43⟩ ⟨144,16⟩ ⟨59,114⟩ 4)) (.splitY2 (.leaf ⟨2,8⟩ ⟨12,-19⟩ ⟨192,-8⟩ 3) (.leaf ⟨0,8⟩ ⟨15,-19⟩ ⟨168,0⟩ 2))))
private theorem c_77 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (229376) (868352) (32768) (16384) t_77 = true := by decide +kernel
private def t_78 : TwoVarTree := .splitX2 t_76 t_77
private theorem c_78 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (229376) (868352) (32768) (16384) t_78 = true := combine_splitX2 (by decide) c_76 c_77
private def t_79 : TwoVarTree := .splitY2 t_75 t_78
private theorem c_79 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (229376) (868352) (32768) (16384) t_79 = true := combine_splitY2 (by decide) c_75 c_78
private def t_80 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,11⟩ ⟨11,-17⟩ ⟨218,-16⟩ 4) (.leaf ⟨1,4⟩ ⟨5,-11⟩ ⟨212,-46⟩ 6)) (.splitY3 (.leaf ⟨1,2⟩ ⟨3,-6⟩ ⟨148,-18⟩ 3) (.leaf ⟨1,2⟩ ⟨0,-2⟩ ⟨140,-54⟩ 5))) (.splitX3 (.leafQ3 4) (.leafQ3 4)))
private theorem c_80 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (229376) (901120) (32768) (16384) t_80 = true := by decide +kernel
private def t_81 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨2,8⟩ ⟨13,-26⟩ ⟨176,-20⟩ 2)) .skip) (.leaf ⟨1,3⟩ ⟨17,-30⟩ ⟨198,-8⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨5,-12⟩ ⟨136,-20⟩ 3) .skip) (.splitY2 (.splitX2 .skip (.leaf ⟨1,2⟩ ⟨4,-13⟩ ⟨200,-60⟩ 3)) .skip)))
private theorem c_81 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (229376) (901120) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) (.leaf ⟨0,8⟩ ⟨20,-25⟩ ⟨168,8⟩ 3)) (.splitY2 (.leafQ3 3) (.leafQ3 4))) (.splitY3 (.leaf ⟨1,2⟩ ⟨6,-13⟩ ⟨184,-42⟩ 5) (.leafQ3 6)))
private theorem c_82 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (229376) (901120) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitX2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (229376) (901120) (32768) (16384) t_83 = true := combine_splitX2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY2 t_80 t_83
private theorem c_84 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (229376) (901120) (32768) (16384) t_84 = true := combine_splitY2 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitY3 t_79 t_84
private theorem c_85 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (229376) (884736) (32768) (32768) t_85 = true := combine_splitY3 (by decide) c_79 c_84
private def t_86 : TwoVarTree := .splitX3 t_72 t_85
private theorem c_86 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (196608) (884736) (65536) (32768) t_86 = true := combine_splitX3 (by decide) c_72 c_85
private def t_87 : TwoVarTree := .splitY3 t_57 t_86
private theorem c_87 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (196608) (851968) (65536) (65536) t_87 = true := combine_splitY3 (by decide) c_57 c_86
private def t_88 : TwoVarTree := .splitX3 t_50 t_87
private theorem c_88 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (131072) (851968) (131072) (65536) t_88 = true := combine_splitX3 (by decide) c_50 c_87
private def t_89 : TwoVarTree := .splitX2 t_25 t_88
private theorem c_89 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (131072) (851968) (131072) (65536) t_89 = true := combine_splitX2 (by decide) c_25 c_88
private def t_90 : TwoVarTree := .skip
private theorem c_90 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (131072) (851968) (131072) (65536) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := .splitY2 t_89 t_90
private theorem c_91 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (131072) (851968) (131072) (65536) t_91 = true := combine_splitY2 (by decide) c_89 c_90
private def t_92 : TwoVarTree := (.splitY2 (.splitX2 .skip (.splitY3 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨100,143⟩ 4) .skip) (.splitY2 (.leaf ⟨1,2⟩ ⟨20,-28⟩ ⟨196,-16⟩ 3) .skip)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨20,-24⟩ ⟨200,-8⟩ 4) .skip) (.leaf ⟨1,2⟩ ⟨20,-28⟩ ⟨184,-8⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨21,-24⟩ ⟨176,-12⟩ 4) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,1⟩ ⟨10,-20⟩ ⟨154,-48⟩ 4) (.leafQ3 4))))) .skip)
private theorem c_92 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (32768) (950272) (32768) (32768) t_92 = true := by decide +kernel
private def t_93 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip) (.leaf ⟨1,2⟩ ⟨0,0⟩ ⟨128,0⟩ 5)) (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨15,-18⟩ ⟨212,12⟩ 4) .skip) (.splitY2 (.splitX2 (.leaf ⟨1,2⟩ ⟨9,-19⟩ ⟨204,-36⟩ 4) (.leafQ3 3)) .skip))))
private theorem c_93 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (98304) (933888) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨9,-18⟩ ⟨184,-60⟩ 6) (.leafQ3 7)) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.splitY2 (.leafQ3 3) .skip))))
private theorem c_94 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (98304) (966656) (32768) (16384) t_94 = true := by decide +kernel
private def t_95 : TwoVarTree := .splitY3 t_93 t_94
private theorem c_95 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (98304) (950272) (32768) (32768) t_95 = true := combine_splitY3 (by decide) c_93 c_94
private def t_96 : TwoVarTree := .skip
private theorem c_96 : checkTwoVarTree true (-720896) (884736) (65536) (32768) (98304) (950272) (32768) (32768) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY2 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (98304) (950272) (32768) (32768) t_97 = true := combine_splitY2 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_92 t_97
private theorem c_98 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_92 c_97
private def t_99 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 6)) (.leafQ3 3))
private theorem c_99 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (32768) (933888) (32768) (16384) t_99 = true := by decide +kernel
private def t_100 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leafQ3 3)) (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨26,-29⟩ ⟨152,0⟩ 4) .skip) (.leafQ3 7))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_100 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (32768) (933888) (32768) (16384) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (32768) (933888) (32768) (16384) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 3)))
private theorem c_102 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (32768) (966656) (32768) (16384) t_102 = true := by decide +kernel
private def t_103 : TwoVarTree := .splitY3 t_101 t_102
private theorem c_103 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (32768) (950272) (32768) (32768) t_103 = true := combine_splitY3 (by decide) c_101 c_102
private def t_104 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leafQ3 6) (.leafQ3 3))) (.leafQ3 7))
private theorem c_104 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (98304) (933888) (32768) (16384) t_104 = true := by decide +kernel
private def t_105 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,0⟩ ⟨56,0⟩ ⟨133,166⟩ 5) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leaf ⟨0,4⟩ ⟨21,-20⟩ ⟨152,12⟩ 4) .skip) (.splitY2 (.leaf ⟨0,1⟩ ⟨7,-8⟩ ⟨80,0⟩ 6) .skip))) (.splitX3 (.leafQ3 3) (.leafQ3 4)))
private theorem c_105 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (98304) (933888) (32768) (16384) t_105 = true := by decide +kernel
private def t_106 : TwoVarTree := .splitY2 t_104 t_105
private theorem c_106 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (98304) (933888) (32768) (16384) t_106 = true := combine_splitY2 (by decide) c_104 c_105
private def t_107 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3)) (.splitX2 (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.splitY3 (.leafQ3 5) (.leafQ3 3))) (.leafQ3 4)))
private theorem c_107 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (98304) (966656) (32768) (16384) t_107 = true := by decide +kernel
private def t_108 : TwoVarTree := .splitY3 t_106 t_107
private theorem c_108 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (98304) (950272) (32768) (32768) t_108 = true := combine_splitY3 (by decide) c_106 c_107
private def t_109 : TwoVarTree := .splitX3 t_103 t_108
private theorem c_109 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (65536) (950272) (65536) (32768) t_109 = true := combine_splitX3 (by decide) c_103 c_108
private def t_110 : TwoVarTree := .splitX2 t_98 t_109
private theorem c_110 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (65536) (950272) (65536) (32768) t_110 = true := combine_splitX2 (by decide) c_98 c_109
private def t_111 : TwoVarTree := .skip
private theorem c_111 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (65536) (950272) (65536) (32768) t_111 = true := by decide +kernel
private def t_112 : TwoVarTree := .splitY2 t_110 t_111
private theorem c_112 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (65536) (950272) (65536) (32768) t_112 = true := combine_splitY2 (by decide) c_110 c_111
private def t_113 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 4))) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 4)) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 5))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 2) (.leafQ3 3))) .skip)))
private theorem c_113 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (65536) (1015808) (65536) (32768) t_113 = true := by decide +kernel
private def t_114 : TwoVarTree := (.splitY3 (.splitY2 (.leafQ3 7) (.splitX2 (.leafQ3 4) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.leafQ3 4)))
private theorem c_114 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (32768) (1015808) (32768) (32768) t_114 = true := by decide +kernel
private def t_115 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 3)) (.leafQ3 2))) (.splitY2 (.leafQ3 3) (.splitX2 (.leafQ3 3) (.leafQ3 2))))
private theorem c_115 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (98304) (1015808) (32768) (32768) t_115 = true := by decide +kernel
private def t_116 : TwoVarTree := .splitX3 t_114 t_115
private theorem c_116 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (65536) (1015808) (65536) (32768) t_116 = true := combine_splitX3 (by decide) c_114 c_115
private def t_117 : TwoVarTree := .splitX2 t_113 t_116
private theorem c_117 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (65536) (1015808) (65536) (32768) t_117 = true := combine_splitX2 (by decide) c_113 c_116
private def t_118 : TwoVarTree := .skip
private theorem c_118 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (65536) (1015808) (65536) (32768) t_118 = true := by decide +kernel
private def t_119 : TwoVarTree := .splitY2 t_117 t_118
private theorem c_119 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (65536) (1015808) (65536) (32768) t_119 = true := combine_splitY2 (by decide) c_117 c_118
private def t_120 : TwoVarTree := .splitY3 t_112 t_119
private theorem c_120 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (65536) (983040) (65536) (65536) t_120 = true := combine_splitY3 (by decide) c_112 c_119
private def t_121 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,6⟩ ⟨0,0⟩ ⟨128,0⟩ 5) .skip) (.leaf ⟨1,4⟩ ⟨0,0⟩ ⟨128,0⟩ 6)) (.splitY3 (.splitY2 (.splitX2 (.leaf ⟨0,1⟩ ⟨16,-19⟩ ⟨164,52⟩ 7) (.leaf ⟨1,2⟩ ⟨3,-8⟩ ⟨148,-42⟩ 3)) .skip) (.splitY2 (.splitX2 (.leafQ3 6) (.leaf ⟨2,2⟩ ⟨7,-15⟩ ⟨214,-34⟩ 2)) .skip))))
private theorem c_121 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (163840) (933888) (32768) (16384) t_121 = true := by decide +kernel
private def t_122 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨7,-13⟩ ⟨212,-40⟩ 4) .skip) (.splitY2 (.leafQ3 3) .skip)) (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.leaf ⟨2,2⟩ ⟨7,-17⟩ ⟨218,-44⟩ 3))))
private theorem c_122 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (163840) (966656) (32768) (16384) t_122 = true := by decide +kernel
private def t_123 : TwoVarTree := .splitY3 t_121 t_122
private theorem c_123 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (163840) (950272) (32768) (32768) t_123 = true := combine_splitY3 (by decide) c_121 c_122
private def t_124 : TwoVarTree := .skip
private theorem c_124 : checkTwoVarTree true (-720896) (884736) (65536) (32768) (163840) (950272) (32768) (32768) t_124 = true := by decide +kernel
private def t_125 : TwoVarTree := .splitY2 t_123 t_124
private theorem c_125 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (163840) (950272) (32768) (32768) t_125 = true := combine_splitY2 (by decide) c_123 c_124
private def t_126 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨0,5⟩ ⟨0,0⟩ ⟨64,0⟩ 5) .skip) (.splitY2 (.leaf ⟨0,7⟩ ⟨0,0⟩ ⟨128,0⟩ 4) .skip)) (.splitY3 (.splitY2 (.leaf ⟨1,3⟩ ⟨1,-4⟩ ⟨212,-64⟩ 7) .skip) (.leaf ⟨1,2⟩ ⟨8,-9⟩ ⟨218,40⟩ 3)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) .skip) (.leaf ⟨0,2⟩ ⟨3,-4⟩ ⟨146,-2⟩ 5)) (.splitY3 (.leaf ⟨0,3⟩ ⟨4,-6⟩ ⟨212,-16⟩ 8) (.leafQ3 4)))) .skip))
private theorem c_126 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (229376) (950272) (32768) (32768) t_126 = true := by decide +kernel
private def t_127 : TwoVarTree := .splitX3 t_125 t_126
private theorem c_127 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (196608) (950272) (65536) (32768) t_127 = true := combine_splitX3 (by decide) c_125 c_126
private def t_128 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,1⟩ ⟨5,-10⟩ ⟨136,-32⟩ 4) (.leafQ3 3)) (.splitY3 (.leafQ3 6) (.leafQ3 3))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_128 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (163840) (933888) (32768) (16384) t_128 = true := by decide +kernel
private def t_129 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨20,-28⟩ ⟨212,-16⟩ 4) (.splitY2 (.leaf ⟨0,2⟩ ⟨10,-11⟩ ⟨90,10⟩ 2) .skip)) (.splitY3 (.leaf ⟨1,3⟩ ⟨11,-19⟩ ⟨176,-44⟩ 6) (.splitY2 (.leaf ⟨1,3⟩ ⟨10,-20⟩ ⟨196,-28⟩ 3) .skip))) (.splitX3 (.leafQ3 5) (.leafQ3 5)))
private theorem c_129 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (163840) (933888) (32768) (16384) t_129 = true := by decide +kernel
private def t_130 : TwoVarTree := .splitY2 t_128 t_129
private theorem c_130 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (163840) (933888) (32768) (16384) t_130 = true := combine_splitY2 (by decide) c_128 c_129
private def t_131 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))
private theorem c_131 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (163840) (966656) (32768) (16384) t_131 = true := by decide +kernel
private def t_132 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,2⟩ ⟨11,-11⟩ ⟨94,14⟩ 5) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,3⟩ ⟨13,-19⟩ ⟨204,-24⟩ 3) (.leafQ3 3))) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_132 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (163840) (966656) (32768) (16384) t_132 = true := by decide +kernel
private def t_133 : TwoVarTree := .splitY2 t_131 t_132
private theorem c_133 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (163840) (966656) (32768) (16384) t_133 = true := combine_splitY2 (by decide) c_131 c_132
private def t_134 : TwoVarTree := .splitY3 t_130 t_133
private theorem c_134 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (163840) (950272) (32768) (32768) t_134 = true := combine_splitY3 (by decide) c_130 c_133
private def t_135 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leafQ3 5) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,2⟩ ⟨2,-4⟩ ⟨212,-52⟩ 4) (.leafQ3 3))) (.leafQ3 7))
private theorem c_135 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (229376) (933888) (32768) (16384) t_135 = true := by decide +kernel
private def t_136 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.leaf ⟨2,4⟩ ⟨11,-20⟩ ⟨206,-26⟩ 2)) .skip) (.splitY2 (.leaf ⟨1,3⟩ ⟨11,-16⟩ ⟨214,-4⟩ 2) .skip)) (.splitY3 (.leaf ⟨0,2⟩ ⟨12,-19⟩ ⟨170,16⟩ 5) (.leaf ⟨1,2⟩ ⟨8,-13⟩ ⟨200,-20⟩ 3))) (.splitX3 (.leafQ3 5) (.leafQ3 4)))
private theorem c_136 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (229376) (933888) (32768) (16384) t_136 = true := by decide +kernel
private def t_137 : TwoVarTree := .splitY2 t_135 t_136
private theorem c_137 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (229376) (933888) (32768) (16384) t_137 = true := combine_splitY2 (by decide) c_135 c_136
private def t_138 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))
private theorem c_138 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (229376) (966656) (32768) (16384) t_138 = true := by decide +kernel
private def t_139 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨11,-16⟩ ⟨208,-20⟩ 3) (.leafQ3 3)) (.splitY3 (.leaf ⟨1,2⟩ ⟨9,-13⟩ ⟨216,-4⟩ 3) (.leafQ3 3))) (.splitX3 (.leafQ3 2) (.leafQ3 3)))
private theorem c_139 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (229376) (966656) (32768) (16384) t_139 = true := by decide +kernel
private def t_140 : TwoVarTree := .splitY2 t_138 t_139
private theorem c_140 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (229376) (966656) (32768) (16384) t_140 = true := combine_splitY2 (by decide) c_138 c_139
private def t_141 : TwoVarTree := .splitY3 t_137 t_140
private theorem c_141 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (229376) (950272) (32768) (32768) t_141 = true := combine_splitY3 (by decide) c_137 c_140
private def t_142 : TwoVarTree := .splitX3 t_134 t_141
private theorem c_142 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (196608) (950272) (65536) (32768) t_142 = true := combine_splitX3 (by decide) c_134 c_141
private def t_143 : TwoVarTree := .splitX2 t_127 t_142
private theorem c_143 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (196608) (950272) (65536) (32768) t_143 = true := combine_splitX2 (by decide) c_127 c_142
private def t_144 : TwoVarTree := .skip
private theorem c_144 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (196608) (950272) (65536) (32768) t_144 = true := by decide +kernel
private def t_145 : TwoVarTree := .splitY2 t_143 t_144
private theorem c_145 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (196608) (950272) (65536) (32768) t_145 = true := combine_splitY2 (by decide) c_143 c_144
private def t_146 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 5) (.leafQ3 5))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 3))) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 4))) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 5)) .skip)))
private theorem c_146 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (196608) (1015808) (65536) (32768) t_146 = true := by decide +kernel
private def t_147 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 3) (.leafQ3 2))))
private theorem c_147 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (163840) (1015808) (32768) (32768) t_147 = true := by decide +kernel
private def t_148 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.leafQ3 3))) (.splitY2 (.leafQ3 4) (.splitX2 (.leafQ3 3) (.leafQ3 2))))
private theorem c_148 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (229376) (1015808) (32768) (32768) t_148 = true := by decide +kernel
private def t_149 : TwoVarTree := .splitX3 t_147 t_148
private theorem c_149 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (196608) (1015808) (65536) (32768) t_149 = true := combine_splitX3 (by decide) c_147 c_148
private def t_150 : TwoVarTree := .splitX2 t_146 t_149
private theorem c_150 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (196608) (1015808) (65536) (32768) t_150 = true := combine_splitX2 (by decide) c_146 c_149
private def t_151 : TwoVarTree := .skip
private theorem c_151 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (196608) (1015808) (65536) (32768) t_151 = true := by decide +kernel
private def t_152 : TwoVarTree := .splitY2 t_150 t_151
private theorem c_152 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (196608) (1015808) (65536) (32768) t_152 = true := combine_splitY2 (by decide) c_150 c_151
private def t_153 : TwoVarTree := .splitY3 t_145 t_152
private theorem c_153 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (196608) (983040) (65536) (65536) t_153 = true := combine_splitY3 (by decide) c_145 c_152
private def t_154 : TwoVarTree := .splitX3 t_120 t_153
private theorem c_154 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (131072) (983040) (131072) (65536) t_154 = true := combine_splitX3 (by decide) c_120 c_153
private def t_155 : TwoVarTree := .splitY3 t_91 t_154
private theorem c_155 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (131072) (917504) (131072) (131072) t_155 = true := combine_splitY3 (by decide) c_91 c_154
private def t_156 : TwoVarTree := .splitX2 t_0 t_155
private theorem c_156 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (131072) (917504) (131072) (131072) t_156 = true := combine_splitX2 (by decide) c_0 c_155

def s3_tree_123 : TwoVarTree := t_156
theorem s3_cert_123 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (131072) (917504) (131072) (131072) s3_tree_123 = true := c_156

end DualSmale
