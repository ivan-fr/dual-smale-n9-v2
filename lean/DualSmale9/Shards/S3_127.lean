import DualSmale9.PureKernel

set_option maxRecDepth 65536

namespace DualSmale

private def t_0 : TwoVarTree := .skip
private theorem c_0 : checkTwoVarTree true (-917504) (917504) (131072) (131072) (393216) (851968) (131072) (65536) t_0 = true := by decide +kernel
private def t_1 : TwoVarTree := .skip
private theorem c_1 : checkTwoVarTree true (-753664) (819200) (32768) (32768) (327680) (819200) (65536) (32768) t_1 = true := by decide +kernel
private def t_2 : TwoVarTree := (.splitX2 (.leaf ⟨0,0⟩ ⟨200,-16⟩ ⟨0,1⟩ 2) (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 1))
private theorem c_2 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (294912) (802816) (32768) (16384) t_2 = true := by decide +kernel
private def t_3 : TwoVarTree := (.splitX3 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨1,0⟩ ⟨0,0⟩ 5) (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨35,123⟩ 3)) (.splitX2 (.leaf ⟨0,0⟩ ⟨128,0⟩ ⟨3,15⟩ 4) (.leaf ⟨0,0⟩ ⟨11,-60⟩ ⟨148,-12⟩ 6))) (.splitX2 (.splitY3 (.leaf ⟨0,0⟩ ⟨176,-16⟩ ⟨2,7⟩ 4) (.leaf ⟨0,0⟩ ⟨48,0⟩ ⟨18,103⟩ 4)) (.leaf ⟨-59,27⟩ ⟨78,6⟩ ⟨53,214⟩ 6)))
private theorem c_3 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (294912) (835584) (32768) (16384) t_3 = true := by decide +kernel
private def t_4 : TwoVarTree := .splitY3 t_2 t_3
private theorem c_4 : checkTwoVarTree true (-688128) (802816) (32768) (16384) (294912) (819200) (32768) (32768) t_4 = true := combine_splitY3 (by decide) c_2 c_3
private def t_5 : TwoVarTree := .skip
private theorem c_5 : checkTwoVarTree true (-688128) (835584) (32768) (16384) (294912) (819200) (32768) (32768) t_5 = true := by decide +kernel
private def t_6 : TwoVarTree := .splitY2 t_4 t_5
private theorem c_6 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (294912) (819200) (32768) (32768) t_6 = true := combine_splitY2 (by decide) c_4 c_5
private def t_7 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨0,0⟩ ⟨184,0⟩ ⟨1,3⟩ 4) (.leaf ⟨9,27⟩ ⟨4,-34⟩ ⟨160,-18⟩ 3)) .skip) (.splitY2 (.splitY3 (.leaf ⟨9,33⟩ ⟨9,-62⟩ ⟨128,0⟩ 4) (.splitX2 (.leaf ⟨0,0⟩ ⟨16,0⟩ ⟨1,36⟩ 4) (.leaf ⟨3,5⟩ ⟨1,-4⟩ ⟨148,-32⟩ 2))) .skip))
private theorem c_7 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (360448) (802816) (32768) (16384) t_7 = true := by decide +kernel
private def t_8 : TwoVarTree := (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨5,-62⟩ ⟨140,0⟩ 4) (.leaf ⟨38,0⟩ ⟨-27,-13⟩ ⟨19,-217⟩ 2)) (.splitX2 (.leaf ⟨0,0⟩ ⟨72,0⟩ ⟨22,187⟩ 6) (.leaf ⟨1,3⟩ ⟨2,-3⟩ ⟨208,0⟩ 3))) .skip) (.splitY3 (.splitY2 (.leaf ⟨1,3⟩ ⟨2,-3⟩ ⟨212,16⟩ 5) .skip) (.leaf ⟨1,3⟩ ⟨2,-5⟩ ⟨212,8⟩ 6)))
private theorem c_8 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (360448) (835584) (32768) (16384) t_8 = true := by decide +kernel
private def t_9 : TwoVarTree := .splitY3 t_7 t_8
private theorem c_9 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (360448) (819200) (32768) (32768) t_9 = true := combine_splitY3 (by decide) c_7 c_8
private def t_10 : TwoVarTree := .splitX3 t_6 t_9
private theorem c_10 : checkTwoVarTree true (-688128) (819200) (32768) (32768) (327680) (819200) (65536) (32768) t_10 = true := combine_splitX3 (by decide) c_6 c_9
private def t_11 : TwoVarTree := .splitX2 t_1 t_10
private theorem c_11 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (327680) (819200) (65536) (32768) t_11 = true := combine_splitX2 (by decide) c_1 c_10
private def t_12 : TwoVarTree := .skip
private theorem c_12 : checkTwoVarTree true (-720896) (884736) (65536) (32768) (327680) (819200) (65536) (32768) t_12 = true := by decide +kernel
private def t_13 : TwoVarTree := .splitY2 t_11 t_12
private theorem c_13 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_13 = true := combine_splitY2 (by decide) c_11 c_12
private def t_14 : TwoVarTree := (.leaf ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ 3)
private theorem c_14 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (294912) (802816) (32768) (16384) t_14 = true := by decide +kernel
private def t_15 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,0⟩ ⟨0,0⟩ ⟨0,-5⟩ 2) (.leaf ⟨2,10⟩ ⟨6,-13⟩ ⟨212,-14⟩ 3)) (.splitY3 (.leaf ⟨2,27⟩ ⟨13,-20⟩ ⟨212,16⟩ 4) (.leaf ⟨2,3⟩ ⟨2,-5⟩ ⟨208,-18⟩ 3)))
private theorem c_15 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (294912) (835584) (32768) (16384) t_15 = true := by decide +kernel
private def t_16 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨3,0⟩ ⟨0,0⟩ ⟨0,-5⟩ 2) (.splitY2 (.leafQ3 3) (.leaf ⟨4,12⟩ ⟨8,-13⟩ ⟨208,-32⟩ 3))) (.splitY3 (.leaf ⟨5,40⟩ ⟨0,0⟩ ⟨128,0⟩ 4) (.leaf ⟨1,3⟩ ⟨2,-3⟩ ⟨148,-12⟩ 4)))
private theorem c_16 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (294912) (835584) (32768) (16384) t_16 = true := by decide +kernel
private def t_17 : TwoVarTree := .splitX2 t_15 t_16
private theorem c_17 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (294912) (835584) (32768) (16384) t_17 = true := combine_splitX2 (by decide) c_15 c_16
private def t_18 : TwoVarTree := (.splitY2 (.splitX3 (.splitX2 .skip (.leaf ⟨-24,18⟩ ⟨64,0⟩ ⟨25,59⟩ 2)) (.splitY3 (.splitX2 .skip (.leaf ⟨9,31⟩ ⟨24,-53⟩ ⟨38,0⟩ 2)) (.leaf ⟨7,25⟩ ⟨25,-58⟩ ⟨212,0⟩ 3))) .skip)
private theorem c_18 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (294912) (835584) (32768) (16384) t_18 = true := by decide +kernel
private def t_19 : TwoVarTree := (.splitX3 (.splitY2 (.splitX2 (.leaf ⟨-21,16⟩ ⟨40,2⟩ ⟨41,85⟩ 3) (.leaf ⟨4,25⟩ ⟨15,-26⟩ ⟨128,-8⟩ 4)) (.splitX2 (.leaf ⟨-5,13⟩ ⟨128,0⟩ ⟨0,0⟩ 8) (.leaf ⟨-68,44⟩ ⟨128,20⟩ ⟨45,103⟩ 3))) (.splitY2 (.splitY3 (.leaf ⟨10,31⟩ ⟨17,-35⟩ ⟨152,-16⟩ 3) (.leaf ⟨1,4⟩ ⟨6,-8⟩ ⟨204,-8⟩ 3)) (.splitX2 (.leaf ⟨-23,18⟩ ⟨52,4⟩ ⟨20,45⟩ 2) (.leaf ⟨-68,44⟩ ⟨112,16⟩ ⟨50,115⟩ 3))))
private theorem c_19 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (294912) (835584) (32768) (16384) t_19 = true := by decide +kernel
private def t_20 : TwoVarTree := .splitX2 t_18 t_19
private theorem c_20 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (294912) (835584) (32768) (16384) t_20 = true := combine_splitX2 (by decide) c_18 c_19
private def t_21 : TwoVarTree := .splitY2 t_17 t_20
private theorem c_21 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (294912) (835584) (32768) (16384) t_21 = true := combine_splitY2 (by decide) c_17 c_20
private def t_22 : TwoVarTree := .splitY3 t_14 t_21
private theorem c_22 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (294912) (819200) (32768) (32768) t_22 = true := combine_splitY3 (by decide) c_14 c_21
private def t_23 : TwoVarTree := (.splitX2 (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨14,-127⟩ 3) (.splitY3 (.leaf ⟨13,62⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨7,15⟩ ⟨6,-14⟩ ⟨214,-8⟩ 4))) (.splitX3 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 3) (.splitY3 (.leaf ⟨14,63⟩ ⟨0,0⟩ ⟨128,0⟩ 3) (.leaf ⟨64,0⟩ ⟨0,0⟩ ⟨-5,-64⟩ 3))))
private theorem c_23 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (360448) (802816) (32768) (16384) t_23 = true := by decide +kernel
private def t_24 : TwoVarTree := (.splitX2 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY2 (.leaf ⟨11,30⟩ ⟨13,-50⟩ ⟨80,-8⟩ 2) .skip) (.leaf ⟨10,34⟩ ⟨20,-45⟩ ⟨184,8⟩ 3))) .skip) (.splitX3 (.splitY2 (.leaf ⟨128,0⟩ ⟨0,0⟩ ⟨15,-127⟩ 3) (.leaf ⟨-82,72⟩ ⟨152,8⟩ ⟨35,73⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨64,-4⟩ ⟨-46,-36⟩ ⟨11,-47⟩ 5) (.leaf ⟨-83,79⟩ ⟨144,0⟩ ⟨44,83⟩ 3)) (.leaf ⟨1,7⟩ ⟨7,-9⟩ ⟨200,44⟩ 3))))
private theorem c_24 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (360448) (802816) (32768) (16384) t_24 = true := by decide +kernel
private def t_25 : TwoVarTree := .splitY2 t_23 t_24
private theorem c_25 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (360448) (802816) (32768) (16384) t_25 = true := combine_splitY2 (by decide) c_23 c_24
private def t_26 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨6,10⟩ ⟨2,-11⟩ ⟨152,-32⟩ 3) (.leaf ⟨2,3⟩ ⟨1,-3⟩ ⟨212,-60⟩ 8)) (.splitY3 (.leaf ⟨3,8⟩ ⟨4,-7⟩ ⟨154,8⟩ 3) (.leaf ⟨1,5⟩ ⟨2,-2⟩ ⟨214,40⟩ 4))) (.splitX3 (.splitY3 (.leaf ⟨1,14⟩ ⟨5,-6⟩ ⟨154,4⟩ 4) (.leafQ3 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_26 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (360448) (835584) (32768) (16384) t_26 = true := by decide +kernel
private def t_27 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨5,14⟩ ⟨15,-36⟩ ⟨184,8⟩ 3) .skip) (.splitY2 (.leaf ⟨11,26⟩ ⟨18,-49⟩ ⟨218,-12⟩ 3) .skip)) (.splitY3 (.splitY2 (.leaf ⟨11,19⟩ ⟨6,-35⟩ ⟨192,-34⟩ 3) .skip) (.leaf ⟨5,9⟩ ⟨7,-20⟩ ⟨204,-20⟩ 4)))
private theorem c_27 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (360448) (835584) (32768) (16384) t_27 = true := by decide +kernel
private def t_28 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨4,10⟩ ⟨7,-12⟩ ⟨202,-22⟩ 2) (.leaf ⟨-53,41⟩ ⟨108,8⟩ ⟨55,150⟩ 6)) (.leaf ⟨1,2⟩ ⟨2,-5⟩ ⟨148,-18⟩ 5)) (.splitY3 (.leaf ⟨5,8⟩ ⟨6,-14⟩ ⟨212,-24⟩ 4) (.leaf ⟨2,4⟩ ⟨3,-7⟩ ⟨107,-6⟩ 4)))
private theorem c_28 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (360448) (835584) (32768) (16384) t_28 = true := by decide +kernel
private def t_29 : TwoVarTree := .splitX2 t_27 t_28
private theorem c_29 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (360448) (835584) (32768) (16384) t_29 = true := combine_splitX2 (by decide) c_27 c_28
private def t_30 : TwoVarTree := .splitY2 t_26 t_29
private theorem c_30 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (360448) (835584) (32768) (16384) t_30 = true := combine_splitY2 (by decide) c_26 c_29
private def t_31 : TwoVarTree := .splitY3 t_25 t_30
private theorem c_31 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (360448) (819200) (32768) (32768) t_31 = true := combine_splitY3 (by decide) c_25 c_30
private def t_32 : TwoVarTree := .splitX3 t_22 t_31
private theorem c_32 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (327680) (819200) (65536) (32768) t_32 = true := combine_splitX3 (by decide) c_22 c_31
private def t_33 : TwoVarTree := .splitX2 t_13 t_32
private theorem c_33 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (327680) (819200) (65536) (32768) t_33 = true := combine_splitX2 (by decide) c_13 c_32
private def t_34 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY2 (.splitY3 (.splitX2 (.leaf ⟨0,0⟩ ⟨80,0⟩ ⟨36,175⟩ 4) (.splitX3 (.leaf ⟨-1,5⟩ ⟨6,-11⟩ ⟨212,32⟩ 3) (.leaf ⟨0,5⟩ ⟨2,-3⟩ ⟨200,0⟩ 2))) (.splitX2 (.leaf ⟨0,0⟩ ⟨13,-61⟩ ⟨160,0⟩ 6) (.leaf ⟨-1,9⟩ ⟨1,-2⟩ ⟨204,-12⟩ 6))) .skip) (.splitY3 (.splitY2 (.leaf ⟨-6,2⟩ ⟨38,0⟩ ⟨52,215⟩ 4) .skip) (.splitY2 (.leaf ⟨1,2⟩ ⟨2,-3⟩ ⟨212,20⟩ 8) .skip))))
private theorem c_34 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (294912) (868352) (32768) (16384) t_34 = true := by decide +kernel
private def t_35 : TwoVarTree := (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨2,3⟩ ⟨2,-9⟩ ⟨214,-76⟩ 5) (.splitY2 (.splitX2 (.splitX3 (.leaf ⟨0,2⟩ ⟨3,-4⟩ ⟨180,28⟩ 3) (.leaf ⟨-1,4⟩ ⟨1,-4⟩ ⟨150,-16⟩ 5)) (.leaf ⟨1,1⟩ ⟨1,-3⟩ ⟨152,-22⟩ 3)) .skip)) (.splitY3 (.leaf ⟨0,3⟩ ⟨3,-5⟩ ⟨154,4⟩ 4) (.splitY2 (.leaf ⟨0,3⟩ ⟨1,-2⟩ ⟨154,-28⟩ 5) .skip))))
private theorem c_35 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (294912) (901120) (32768) (16384) t_35 = true := by decide +kernel
private def t_36 : TwoVarTree := .splitY3 t_34 t_35
private theorem c_36 : checkTwoVarTree true (-720896) (819200) (65536) (32768) (294912) (884736) (32768) (32768) t_36 = true := combine_splitY3 (by decide) c_34 c_35
private def t_37 : TwoVarTree := .skip
private theorem c_37 : checkTwoVarTree true (-720896) (884736) (65536) (32768) (294912) (884736) (32768) (32768) t_37 = true := by decide +kernel
private def t_38 : TwoVarTree := .splitY2 t_36 t_37
private theorem c_38 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (294912) (884736) (32768) (32768) t_38 = true := combine_splitY2 (by decide) c_36 c_37
private def t_39 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨3,-4⟩ ⟨212,36⟩ 4) (.leaf ⟨1,3⟩ ⟨1,-3⟩ ⟨212,-4⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨0,3⟩ ⟨1,-3⟩ ⟨212,36⟩ 4) .skip) (.leaf ⟨1,3⟩ ⟨2,-3⟩ ⟨212,0⟩ 3)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨2,-9⟩ ⟨218,-8⟩ 3) (.leaf ⟨1,2⟩ ⟨1,-2⟩ ⟨212,-24⟩ 4)) (.splitY3 (.leaf ⟨1,2⟩ ⟨0,-2⟩ ⟨212,-28⟩ 5) (.leaf ⟨0,2⟩ ⟨0,-3⟩ ⟨186,-4⟩ 8)))) .skip))
private theorem c_39 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (360448) (884736) (32768) (32768) t_39 = true := by decide +kernel
private def t_40 : TwoVarTree := .splitX3 t_38 t_39
private theorem c_40 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_40 = true := combine_splitX3 (by decide) c_38 c_39
private def t_41 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨-1,6⟩ ⟨2,-2⟩ ⟨192,24⟩ 4) (.leaf ⟨-1,5⟩ ⟨7,-8⟩ ⟨200,40⟩ 5)) (.leaf ⟨3,7⟩ ⟨7,-13⟩ ⟨212,-12⟩ 4)) (.splitY3 (.leaf ⟨2,3⟩ ⟨3,-5⟩ ⟨212,-28⟩ 3) (.leaf ⟨1,3⟩ ⟨3,-5⟩ ⟨212,-20⟩ 4)))
private theorem c_41 : checkTwoVarTree true (-622592) (819200) (32768) (32768) (294912) (868352) (32768) (16384) t_41 = true := by decide +kernel
private def t_42 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leafQ3 3) (.leafQ3 4)) (.leafQ3 3)) (.splitY3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_42 : checkTwoVarTree true (-557056) (819200) (32768) (32768) (294912) (868352) (32768) (16384) t_42 = true := by decide +kernel
private def t_43 : TwoVarTree := .splitX2 t_41 t_42
private theorem c_43 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (294912) (868352) (32768) (16384) t_43 = true := combine_splitX2 (by decide) c_41 c_42
private def t_44 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨4,15⟩ ⟨21,-42⟩ ⟨212,0⟩ 3) .skip) (.splitY2 (.leaf ⟨2,15⟩ ⟨21,-31⟩ ⟨216,20⟩ 3) .skip)) (.splitY3 (.splitY2 (.leaf ⟨5,14⟩ ⟨13,-30⟩ ⟨208,-12⟩ 3) .skip) (.splitY2 (.leaf ⟨1,3⟩ ⟨7,-10⟩ ⟨212,28⟩ 3) .skip)))
private theorem c_44 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (294912) (868352) (32768) (16384) t_44 = true := by decide +kernel
private def t_45 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨5,13⟩ ⟨17,-25⟩ ⟨216,0⟩ 3) (.leaf ⟨3,9⟩ ⟨17,-28⟩ ⟨184,0⟩ 3)) (.leaf ⟨-1,7⟩ ⟨11,-13⟩ ⟨212,16⟩ 3)) (.splitY3 (.leaf ⟨-1,4⟩ ⟨7,-7⟩ ⟨192,40⟩ 5) (.leaf ⟨3,5⟩ ⟨7,-13⟩ ⟨208,-40⟩ 4)))
private theorem c_45 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (294912) (868352) (32768) (16384) t_45 = true := by decide +kernel
private def t_46 : TwoVarTree := .splitX2 t_44 t_45
private theorem c_46 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (294912) (868352) (32768) (16384) t_46 = true := combine_splitX2 (by decide) c_44 c_45
private def t_47 : TwoVarTree := .splitY2 t_43 t_46
private theorem c_47 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (294912) (868352) (32768) (16384) t_47 = true := combine_splitY2 (by decide) c_43 c_46
private def t_48 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,4⟩ ⟨4,-7⟩ ⟨154,-6⟩ 3) (.leafQ3 5)) (.splitY3 (.leafQ3 8) (.leafQ3 3))) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_48 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (294912) (901120) (32768) (16384) t_48 = true := by decide +kernel
private def t_49 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨13,-15⟩ ⟨212,40⟩ 3) (.leaf ⟨1,2⟩ ⟨4,-10⟩ ⟨150,-36⟩ 4)) (.splitY3 (.splitY2 (.leaf ⟨0,3⟩ ⟨7,-6⟩ ⟨212,36⟩ 3) .skip) (.leaf ⟨-1,4⟩ ⟨7,-8⟩ ⟨212,20⟩ 6))) (.splitX3 (.splitY3 (.leaf ⟨0,3⟩ ⟨7,-9⟩ ⟨208,8⟩ 5) (.leafQ3 4)) (.splitY3 (.leaf ⟨0,2⟩ ⟨2,-5⟩ ⟨106,-2⟩ 3) (.leafQ3 3))))
private theorem c_49 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (294912) (901120) (32768) (16384) t_49 = true := by decide +kernel
private def t_50 : TwoVarTree := .splitY2 t_48 t_49
private theorem c_50 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (294912) (901120) (32768) (16384) t_50 = true := combine_splitY2 (by decide) c_48 c_49
private def t_51 : TwoVarTree := .splitY3 t_47 t_50
private theorem c_51 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (294912) (884736) (32768) (32768) t_51 = true := combine_splitY3 (by decide) c_47 c_50
private def t_52 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨152,2⟩ 3) (.leafQ3 6)) (.splitY3 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨212,12⟩ 6) (.leafQ3 3))) (.splitX3 (.leafQ3 4) (.leafQ3 3)))
private theorem c_52 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (360448) (868352) (32768) (16384) t_52 = true := by decide +kernel
private def t_53 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨2,3⟩ ⟨6,-11⟩ ⟨212,-16⟩ 3) (.leaf ⟨1,3⟩ ⟨5,-9⟩ ⟨204,-12⟩ 4)) (.splitY3 (.leaf ⟨3,3⟩ ⟨0,-11⟩ ⟨140,-50⟩ 3) (.splitY2 (.leaf ⟨3,3⟩ ⟨3,-9⟩ ⟨218,-44⟩ 2) .skip)))
private theorem c_53 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (360448) (868352) (32768) (16384) t_53 = true := by decide +kernel
private def t_54 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,2⟩ ⟨3,-4⟩ ⟨148,-16⟩ 3) (.leaf ⟨1,12⟩ ⟨13,-18⟩ ⟨218,16⟩ 3)) (.leaf ⟨1,2⟩ ⟨4,-5⟩ ⟨212,0⟩ 4)) (.splitY3 (.leaf ⟨3,4⟩ ⟨4,-9⟩ ⟨212,-32⟩ 3) (.leafQ3 4)))
private theorem c_54 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (360448) (868352) (32768) (16384) t_54 = true := by decide +kernel
private def t_55 : TwoVarTree := .splitX2 t_53 t_54
private theorem c_55 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (360448) (868352) (32768) (16384) t_55 = true := combine_splitX2 (by decide) c_53 c_54
private def t_56 : TwoVarTree := .splitY2 t_52 t_55
private theorem c_56 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (360448) (868352) (32768) (16384) t_56 = true := combine_splitY2 (by decide) c_52 c_55
private def t_57 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 6) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_57 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (360448) (901120) (32768) (16384) t_57 = true := by decide +kernel
private def t_58 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,3⟩ ⟨4,-6⟩ ⟨154,2⟩ 3) (.leaf ⟨2,4⟩ ⟨9,-13⟩ ⟨218,32⟩ 3)) (.splitY3 (.leaf ⟨1,2⟩ ⟨1,-3⟩ ⟨152,-14⟩ 3) (.leaf ⟨0,3⟩ ⟨3,-5⟩ ⟨212,-4⟩ 3))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 4)))
private theorem c_58 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (360448) (901120) (32768) (16384) t_58 = true := by decide +kernel
private def t_59 : TwoVarTree := .splitY2 t_57 t_58
private theorem c_59 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (360448) (901120) (32768) (16384) t_59 = true := combine_splitY2 (by decide) c_57 c_58
private def t_60 : TwoVarTree := .splitY3 t_56 t_59
private theorem c_60 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (360448) (884736) (32768) (32768) t_60 = true := combine_splitY3 (by decide) c_56 c_59
private def t_61 : TwoVarTree := .splitX3 t_51 t_60
private theorem c_61 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (327680) (884736) (65536) (32768) t_61 = true := combine_splitX3 (by decide) c_51 c_60
private def t_62 : TwoVarTree := .splitX2 t_40 t_61
private theorem c_62 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (327680) (884736) (65536) (32768) t_62 = true := combine_splitX2 (by decide) c_40 c_61
private def t_63 : TwoVarTree := .splitY3 t_33 t_62
private theorem c_63 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (327680) (851968) (65536) (65536) t_63 = true := combine_splitY3 (by decide) c_33 c_62
private def t_64 : TwoVarTree := .skip
private theorem c_64 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (327680) (851968) (65536) (65536) t_64 = true := by decide +kernel
private def t_65 : TwoVarTree := .splitY2 t_63 t_64
private theorem c_65 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (327680) (851968) (65536) (65536) t_65 = true := combine_splitY2 (by decide) c_63 c_64
private def t_66 : TwoVarTree := (.splitY2 (.splitY3 (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨1,3⟩ ⟨2,-5⟩ ⟨204,44⟩ 7) .skip) (.splitY2 (.leaf ⟨-17,7⟩ ⟨38,0⟩ ⟨13,218⟩ 4) .skip)) (.splitY3 (.leaf ⟨2,3⟩ ⟨0,-3⟩ ⟨148,-12⟩ 8) (.splitY2 (.leaf ⟨1,3⟩ ⟨2,-3⟩ ⟨212,44⟩ 3) .skip)))) (.splitX2 .skip (.splitX3 (.splitY3 (.splitY2 (.leafQ3 4) .skip) (.leaf ⟨2,1⟩ ⟨-1,-4⟩ ⟨150,-48⟩ 4)) (.splitY3 (.leaf ⟨0,4⟩ ⟨1,-2⟩ ⟨212,16⟩ 5) (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨216,48⟩ 4))))) .skip)
private theorem c_66 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (425984) (819200) (32768) (32768) t_66 = true := by decide +kernel
private def t_67 : TwoVarTree := (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨3,8⟩ ⟨1,-5⟩ ⟨216,-8⟩ 2) (.leaf ⟨1,2⟩ ⟨1,-1⟩ ⟨148,24⟩ 5)) (.splitY3 (.leafQ3 4) (.leaf ⟨2,3⟩ ⟨1,-2⟩ ⟨212,-32⟩ 3)))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 4) (.leafQ3 3))) .skip))
private theorem c_67 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (491520) (819200) (32768) (32768) t_67 = true := by decide +kernel
private def t_68 : TwoVarTree := .splitX3 t_66 t_67
private theorem c_68 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (458752) (819200) (65536) (32768) t_68 = true := combine_splitX3 (by decide) c_66 c_67
private def t_69 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,3⟩ ⟨1,-2⟩ ⟨144,-16⟩ 5) (.leaf ⟨4,13⟩ ⟨3,-6⟩ ⟨218,12⟩ 2)) (.splitY3 (.leaf ⟨9,18⟩ ⟨5,-12⟩ ⟨218,-2⟩ 4) (.leaf ⟨2,4⟩ ⟨1,-2⟩ ⟨154,8⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨3,5⟩ ⟨1,-3⟩ ⟨114,-14⟩ 3) (.leaf ⟨3,5⟩ ⟨1,-3⟩ ⟨126,-14⟩ 3)) (.splitY3 (.leaf ⟨3,5⟩ ⟨1,-3⟩ ⟨212,-28⟩ 4) (.leaf ⟨4,4⟩ ⟨1,-3⟩ ⟨212,-36⟩ 3))))
private theorem c_69 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (425984) (802816) (32768) (16384) t_69 = true := by decide +kernel
private def t_70 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.leaf ⟨4,10⟩ ⟨5,-15⟩ ⟨128,0⟩ 2) .skip) (.splitY2 (.leaf ⟨2,5⟩ ⟨4,-7⟩ ⟨148,12⟩ 2) .skip)) (.splitY3 (.splitY2 (.leaf ⟨9,22⟩ ⟨12,-28⟩ ⟨216,24⟩ 3) .skip) (.leaf ⟨3,3⟩ ⟨2,-7⟩ ⟨208,-24⟩ 3)))
private theorem c_70 : checkTwoVarTree true (-622592) (884736) (32768) (32768) (425984) (802816) (32768) (16384) t_70 = true := by decide +kernel
private def t_71 : TwoVarTree := (.splitX3 (.splitY3 (.leaf ⟨1,4⟩ ⟨3,-5⟩ ⟨136,12⟩ 3) (.leaf ⟨1,4⟩ ⟨5,-6⟩ ⟨200,48⟩ 3)) (.splitY3 (.splitY2 (.leaf ⟨3,3⟩ ⟨0,-4⟩ ⟨200,-68⟩ 3) (.leaf ⟨3,12⟩ ⟨7,-10⟩ ⟨200,24⟩ 2)) (.leaf ⟨2,3⟩ ⟨0,-3⟩ ⟨200,-70⟩ 4)))
private theorem c_71 : checkTwoVarTree true (-557056) (884736) (32768) (32768) (425984) (802816) (32768) (16384) t_71 = true := by decide +kernel
private def t_72 : TwoVarTree := .splitX2 t_70 t_71
private theorem c_72 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (425984) (802816) (32768) (16384) t_72 = true := combine_splitX2 (by decide) c_70 c_71
private def t_73 : TwoVarTree := .splitY2 t_69 t_72
private theorem c_73 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (425984) (802816) (32768) (16384) t_73 = true := combine_splitY2 (by decide) c_69 c_72
private def t_74 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,13⟩ ⟨1,-2⟩ ⟨202,-20⟩ 4) (.leaf ⟨3,3⟩ ⟨1,-3⟩ ⟨212,-80⟩ 3)) (.leafQ3 4)) (.splitX3 (.leafQ3 7) (.leafQ3 4)))
private theorem c_74 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (425984) (835584) (32768) (16384) t_74 = true := by decide +kernel
private def t_75 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨3,5⟩ ⟨5,-11⟩ ⟨154,8⟩ 3) (.splitY2 (.leaf ⟨-1,4⟩ ⟨2,-3⟩ ⟨212,80⟩ 3) .skip)) (.splitY3 (.leaf ⟨1,3⟩ ⟨2,-3⟩ ⟨200,24⟩ 4) (.leaf ⟨3,3⟩ ⟨2,-7⟩ ⟨154,-16⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨3,-2⟩ ⟨200,62⟩ 4) (.leaf ⟨0,3⟩ ⟨3,-2⟩ ⟨212,66⟩ 4)) (.splitY3 (.leafQ3 4) (.leafQ3 3))))
private theorem c_75 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (425984) (835584) (32768) (16384) t_75 = true := by decide +kernel
private def t_76 : TwoVarTree := .splitY2 t_74 t_75
private theorem c_76 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (425984) (835584) (32768) (16384) t_76 = true := combine_splitY2 (by decide) c_74 c_75
private def t_77 : TwoVarTree := .splitY3 t_73 t_76
private theorem c_77 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (425984) (819200) (32768) (32768) t_77 = true := combine_splitY3 (by decide) c_73 c_76
private def t_78 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨2,4⟩ ⟨0,-3⟩ ⟨212,-24⟩ 5) (.leaf ⟨7,14⟩ ⟨4,-8⟩ ⟨218,8⟩ 3)) (.splitY3 (.leaf ⟨1,8⟩ ⟨2,-1⟩ ⟨212,66⟩ 3) (.leaf ⟨3,3⟩ ⟨-1,-3⟩ ⟨212,-52⟩ 3))) (.splitX3 (.splitY3 (.leaf ⟨3,8⟩ ⟨2,-3⟩ ⟨212,36⟩ 2) (.leaf ⟨3,8⟩ ⟨1,-3⟩ ⟨214,4⟩ 2)) (.splitY3 (.leaf ⟨3,7⟩ ⟨1,-2⟩ ⟨154,4⟩ 2) (.leafQ3 2))))
private theorem c_78 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (491520) (802816) (32768) (16384) t_78 = true := by decide +kernel
private def t_79 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨7,13⟩ ⟨4,-21⟩ ⟨214,6⟩ 4) (.leaf ⟨2,5⟩ ⟨3,-4⟩ ⟨212,36⟩ 2)) (.splitY3 (.leaf ⟨2,3⟩ ⟨0,-3⟩ ⟨212,-26⟩ 4) (.leafQ3 3))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_79 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (491520) (802816) (32768) (16384) t_79 = true := by decide +kernel
private def t_80 : TwoVarTree := .splitY2 t_78 t_79
private theorem c_80 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (802816) (32768) (16384) t_80 = true := combine_splitY2 (by decide) c_78 c_79
private def t_81 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 3)) (.splitX3 (.leafQ3 3) (.leafQ3 2)))
private theorem c_81 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (491520) (835584) (32768) (16384) t_81 = true := by decide +kernel
private def t_82 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨1,-2⟩ ⟨212,28⟩ 4) (.leafQ3 4)) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 3)))
private theorem c_82 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (491520) (835584) (32768) (16384) t_82 = true := by decide +kernel
private def t_83 : TwoVarTree := .splitY2 t_81 t_82
private theorem c_83 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (835584) (32768) (16384) t_83 = true := combine_splitY2 (by decide) c_81 c_82
private def t_84 : TwoVarTree := .splitY3 t_80 t_83
private theorem c_84 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (819200) (32768) (32768) t_84 = true := combine_splitY3 (by decide) c_80 c_83
private def t_85 : TwoVarTree := .splitX3 t_77 t_84
private theorem c_85 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (458752) (819200) (65536) (32768) t_85 = true := combine_splitX3 (by decide) c_77 c_84
private def t_86 : TwoVarTree := .splitX2 t_68 t_85
private theorem c_86 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (458752) (819200) (65536) (32768) t_86 = true := combine_splitX2 (by decide) c_68 c_85
private def t_87 : TwoVarTree := .skip
private theorem c_87 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (458752) (819200) (65536) (32768) t_87 = true := by decide +kernel
private def t_88 : TwoVarTree := .splitY2 t_86 t_87
private theorem c_88 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (458752) (819200) (65536) (32768) t_88 = true := combine_splitY2 (by decide) c_86 c_87
private def t_89 : TwoVarTree := (.splitX3 (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨1,-3⟩ ⟨212,36⟩ 3) (.leaf ⟨0,3⟩ ⟨1,-3⟩ ⟨212,20⟩ 3)) (.leafQ3 6))) .skip) (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 6) (.leafQ3 3))) .skip)) (.splitY3 (.splitY2 (.splitX2 .skip (.splitX3 (.leafQ3 3) (.leafQ3 2))) .skip) (.splitY2 (.splitX2 .skip (.leafQ3 7)) .skip)))
private theorem c_89 : checkTwoVarTree true (-720896) (851968) (65536) (65536) (458752) (884736) (65536) (32768) t_89 = true := by decide +kernel
private def t_90 : TwoVarTree := (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2)))
private theorem c_90 : checkTwoVarTree true (-589824) (819200) (65536) (32768) (425984) (868352) (32768) (16384) t_90 = true := by decide +kernel
private def t_91 : TwoVarTree := (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨1,3⟩ ⟨3,-4⟩ ⟨154,20⟩ 2) (.leaf ⟨2,3⟩ ⟨3,-7⟩ ⟨214,-14⟩ 2)) (.splitY3 (.leaf ⟨3,10⟩ ⟨5,-19⟩ ⟨218,14⟩ 6) (.leafQ3 4))) (.splitX3 (.splitY3 (.leafQ3 4) (.leafQ3 3)) (.leafQ3 3)))
private theorem c_91 : checkTwoVarTree true (-589824) (884736) (65536) (32768) (425984) (868352) (32768) (16384) t_91 = true := by decide +kernel
private def t_92 : TwoVarTree := .splitY2 t_90 t_91
private theorem c_92 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (425984) (868352) (32768) (16384) t_92 = true := combine_splitY2 (by decide) c_90 c_91
private def t_93 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.leafQ3 3)) (.splitX2 (.splitX3 (.splitY3 (.leaf ⟨0,3⟩ ⟨2,-3⟩ ⟨214,-6⟩ 3) (.leafQ3 3)) (.leafQ3 4)) (.splitX3 (.leafQ3 3) (.leafQ3 2))))
private theorem c_93 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (425984) (901120) (32768) (16384) t_93 = true := by decide +kernel
private def t_94 : TwoVarTree := .splitY3 t_92 t_93
private theorem c_94 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (425984) (884736) (32768) (32768) t_94 = true := combine_splitY3 (by decide) c_92 c_93
private def t_95 : TwoVarTree := (.splitY2 (.splitX2 (.splitX3 (.leafQ3 2) (.leafQ3 2)) (.splitX3 (.leafQ3 2) (.leafQ3 2))) (.splitX2 (.splitX3 (.leafQ3 4) (.leafQ3 3)) (.splitX3 (.leafQ3 2) (.leafQ3 2))))
private theorem c_95 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (868352) (32768) (16384) t_95 = true := by decide +kernel
private def t_96 : TwoVarTree := (.splitY2 (.splitX2 (.leafQ3 3) (.leafQ3 2)) (.splitX2 (.splitX3 (.leafQ3 3) (.leafQ3 2)) (.leafQ3 3)))
private theorem c_96 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (901120) (32768) (16384) t_96 = true := by decide +kernel
private def t_97 : TwoVarTree := .splitY3 t_95 t_96
private theorem c_97 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (491520) (884736) (32768) (32768) t_97 = true := combine_splitY3 (by decide) c_95 c_96
private def t_98 : TwoVarTree := .splitX3 t_94 t_97
private theorem c_98 : checkTwoVarTree true (-589824) (851968) (65536) (65536) (458752) (884736) (65536) (32768) t_98 = true := combine_splitX3 (by decide) c_94 c_97
private def t_99 : TwoVarTree := .splitX2 t_89 t_98
private theorem c_99 : checkTwoVarTree true (-655360) (851968) (131072) (65536) (458752) (884736) (65536) (32768) t_99 = true := combine_splitX2 (by decide) c_89 c_98
private def t_100 : TwoVarTree := .skip
private theorem c_100 : checkTwoVarTree true (-655360) (983040) (131072) (65536) (458752) (884736) (65536) (32768) t_100 = true := by decide +kernel
private def t_101 : TwoVarTree := .splitY2 t_99 t_100
private theorem c_101 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (458752) (884736) (65536) (32768) t_101 = true := combine_splitY2 (by decide) c_99 c_100
private def t_102 : TwoVarTree := .splitY3 t_88 t_101
private theorem c_102 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (458752) (851968) (65536) (65536) t_102 = true := combine_splitY3 (by decide) c_88 c_101
private def t_103 : TwoVarTree := .splitX3 t_65 t_102
private theorem c_103 : checkTwoVarTree true (-655360) (917504) (131072) (131072) (393216) (851968) (131072) (65536) t_103 = true := combine_splitX3 (by decide) c_65 c_102
private def t_104 : TwoVarTree := .splitX2 t_0 t_103
private theorem c_104 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (393216) (851968) (131072) (65536) t_104 = true := combine_splitX2 (by decide) c_0 c_103

def s3_tree_127 : TwoVarTree := t_104
theorem s3_cert_127 : checkTwoVarTree true (-786432) (917504) (262144) (131072) (393216) (851968) (131072) (65536) s3_tree_127 = true := c_104

end DualSmale
